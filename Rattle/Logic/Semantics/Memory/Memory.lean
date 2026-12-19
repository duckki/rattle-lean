-- Modified by Anthropic, 2026-12-14
-- Ported from rattle/logic/semantics/memory/src/Memory.antt

module

public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Memory.Result

@[expose] public section
namespace Rattle.Memory

open Rattle.Language
open Rattle.Language.MemoryOp
open Rattle.Language.Byte
open Rattle.Language.Provenance
open Result

-- Memory is a list of blocks, which the machine places wherever it likes. A pointer can access only
-- the block that its provenance names, even if another block has its address.
abbrev ThreadId : Type := Nat

inductive BlockKind : Type where
  | stack : BlockKind
  | pages : BlockKind
  | static : StaticId → BlockKind
  | thread_local : StaticId → (owner : ThreadId) → BlockKind

open BlockKind

def is_stack : BlockKind → Bool
  | stack => true
  | _ => false

def is_pages : BlockKind → Bool
  | BlockKind.pages => true
  | _ => false

def is_thread_local : BlockKind → Bool
  | thread_local _ _ => true
  | _ => false

structure Block : Type where
  kind : BlockKind
  addresses : Range
  contents : (address : Nat) → Byte
  holes : List Range  -- the parts of a mapping that have been unmapped
  live : Bool
  exposed : Bool
  writable : Bool

-- A block's id is its position. A freed block stays in the list, so that its id isn't reused.
abbrev Memory : Type := List Block

def new_block : BlockKind → Range → (contents : Nat → Byte) → Block
  | kind, addresses, contents =>
      {
        kind := kind,
        addresses := addresses,
        contents := contents,
        holes := [],
        live := true,
        exposed := false,
        writable := true
      }

def has_address : Block → Nat → Bool
  | block, address =>
      block.live
      && in_range block.addresses address
      && not (any (fun hole => in_range hole address) block.holes)

def is_clear_of : Range → Block → Bool
  | new, old =>
      (match (old.live && overlap old.addresses new) with
        | true => all_below new.size fun i => not (has_address old (new.start + i))
        | false => true)

def pointer_into : BlockId → (address : Nat) → Pointer
  | id, address => { address := address, provenance := Provenance.to_block id }

-- A block may go anywhere that is aligned, not null and clear of the live blocks.
--
-- With no such place, a stack allocation can only abort. So a pass that removes one has to assume
-- that the address space never fills up.
def allocate : Target → Block → (align : Nat) → Memory → Result (Pointer × Memory)
  | target, new, align, memory => do
      assume (ltb 0 new.addresses.start && eqb (new.addresses.start % align) 0)
      assume (ltb (end_of new.addresses) (address_space target))
      assume (all (is_clear_of new.addresses) memory)
      done (pointer_into (List.length memory) new.addresses.start, memory ++ [new])

def block_id : Pointer → Option BlockId
  | pointer =>
      (match pointer.provenance with
        | Provenance.to_block id => some id
        | _ => none)

-- The block that `size` bytes at the pointer are in.
def access (memory : Memory) (pointer : Pointer) : (size : Nat) → Result (BlockId × Block)
  | size => do
      let id ← required (block_id pointer)
      let block ← required memory[id]?
      require (block.live && is_inside (range pointer.address size) block.addresses)
      require (not (any (overlap (range pointer.address size)) block.holes))
      done (id, block)

-- An access of no bytes only has to be aligned.
def load_bytes (memory : Memory) (pointer : Pointer) : (size align : Nat) → Result Bytes
  | size, align =>
      require (eqb (pointer.address % align) 0)
      >> cond (eqb size 0) ((done fun _ => uninit) : Result Bytes) do
        let found ← access memory pointer size
        done
          (overwrite (range 0 size) (from_offset pointer.address found.2.contents)
            fun _ => uninit)

def write_block (memory : Memory) (pointer : Pointer)
    : (size : Nat) → Bytes → BlockId × Block → Result Memory
  | size, bytes, (id, block) =>
      require block.writable
      >> done
          (List.set memory id
            {
              block with
                contents := overwrite (range pointer.address size) bytes block.contents
            })

def store_bytes (memory : Memory) (pointer : Pointer)
    : (size align : Nat) → Bytes → Result Memory
  | size, align, bytes =>
      require (eqb (pointer.address % align) 0)
      >> cond (eqb size 0) (done memory)
          (access memory pointer size >>= (write_block memory pointer) size bytes)

-- Only a whole block can be freed, and only in the way that it was allocated.
def deallocate (memory : Memory) (pointer : Pointer)
    : (size : Nat) → (may_free : BlockKind → Bool) → Result Memory
  | size, may_free => do
      let found ← access memory pointer size
      let (id, block) := found
      require (eqb size block.addresses.size && may_free block.kind)
      done (List.set memory id ({ block with live := false }))

-- Any run of a mapping's pages can be unmapped, and its last page may be short.
def unmap (memory : Memory) (pointer : Pointer) : (page_size size : Nat) → Result Memory
  | page_size, size => do
      let found ← access memory pointer size
      let (id, block) := found
      let hole := range pointer.address size
      let ends_a_page :=
        eqb (size % page_size) 0 || eqb (end_of hole) (end_of block.addresses)
      require (is_pages block.kind && eqb (hole.start % page_size) 0 && ends_a_page)
      done
        (List.set memory id
          ({
            block with
              holes := hole :: block.holes,
              live := block.live && ltb size block.addresses.size
          }))

def mark_exposed : Option BlockId → Memory → Memory
  | none, memory => memory
  | (some id), memory =>
      (match memory[id]? with
        | some block => List.set memory id ({ block with exposed := true })
        | none => memory)

def exposes : (address : Nat) → Block → Bool
  | address, block => block.exposed && has_address block address

def holds_static : StaticId → Block → Bool
  | id, block =>
      (match block.kind with
        | static own => eqb own id
        | _ => false)

-- The first block from id `first` on that passes a test.
def find_block : (Block → Bool) → (first : BlockId) → Memory → Option (BlockId × Block)
  | _, _, [] => none
  | test, id, (block :: rest) =>
      let later := find_block test (id + 1) rest;
      cond (test block) (some (id, block)) later

-- A cast from an address gets the provenance of the exposed block that it is inside, or else none.
-- So it never faults. To get a pointer past a block's end, cast one inside it and then move that.
def cast_pointer : (address : Nat) → Option (BlockId × Block) → Pointer
  | address, (some found) => pointer_into found.1 address
  | address, none => { address := address, provenance := Provenance.no_provenance }

-- What the machine chooses at each operation: an address, or `none` to run out of memory.
def MemoryChoice : MemoryOp → Type
  | MemoryOp.allocate_stack _ _ => Nat
  | map_pages _ => Option Nat
  | _ => Unit

def perform_memory
    : Target → (o : MemoryOp) → MemoryChoice o → Memory → Result (MemoryAnswer o × Memory)
  | _, (load pointer size align), _, memory => do
      let bytes ← load_bytes memory pointer size align
      done (bytes, memory)
  | _, (store pointer size align bytes), _, memory => do
      let changed ← store_bytes memory pointer size align bytes
      done ((), changed)
  | target, (MemoryOp.allocate_stack size align), address, memory =>
      allocate target (new_block stack (range address size) fun _ => uninit) align memory
  | _, (MemoryOp.free_stack pointer size), _, memory => do
      let changed ← deallocate memory pointer size is_stack
      done ((), changed)
  | _, (MemoryOp.free_thread_local pointer size), _, memory => do
      let changed ← deallocate memory pointer size is_thread_local
      done ((), changed)
  | _, (map_pages _), none, memory => done (none, memory)
  | target, (map_pages size), (some address), memory => do
      let mapped ←
        allocate target
          (new_block BlockKind.pages (range address size)
            fun _ => byte 0 Provenance.no_provenance)
          target.page_size memory
      done (some mapped.1, mapped.2)
  | target, (unmap_pages pointer size), _, memory => do
      let changed ← unmap memory pointer target.page_size size
      done ((), changed)
  | _, (MemoryOp.expose pointer), _, memory =>
      done ((), mark_exposed (block_id pointer) memory)
  | _, (MemoryOp.find_exposed address), _, memory =>
      done (cast_pointer address (find_block (exposes address) 0 memory), memory)
  | _, (MemoryOp.find_static id), _, memory => do
      let found ← required (find_block (holds_static id) 0 memory)
      done (pointer_into found.1 found.2.addresses.start, memory)

end Rattle.Memory
