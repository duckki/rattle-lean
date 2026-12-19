-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Coroutine.antt

module

public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax

@[expose] public section
namespace Rattle.Denotation

open Rattle.Language
open Rattle.Language.Statement
open Rattle.Language.Arms
open Rattle.Language.Operand
open Rattle.Language.Ty
open Rattle.Language.Rvalue
open Rattle.Language.Body
open Rattle.Language.IntTy
open Rattle.Language.AbortKind

-- A coroutine is a struct and an ordinary function that resumes it. The machine has no part in it.
--
-- The struct holds a tag, which names a label, and the locals that live or are borrowed across a
-- yield. A variable that wasn't saved has no value after a resume, so reading it faults.
def append : Body → Body → Body
  | Body.skip, second => second
  | (Body.seq statement rest), second => statement ⨾ append rest second

def first_of : Option Body → Option Body → Option Body
  | (some body), _ => some body
  | none, other => other

-- What is left to run from the first label with this number. One inside `with_storage` isn't found.
mutual
  def from_label (number : Nat) : Body → Option Body
    | Body.skip => none
    | Body.seq first rest =>
        first_of (Language.bind (inside number first) fun part => some (append part rest))
          (from_label number rest)

  def inside (number : Nat) : Statement → Option Body
    | label own => only_if (eqb own number) Body.skip
    | block body =>
        Language.bind (from_label number body) fun part => some (block part ⨾ Body.skip)
    | Statement.loop body =>
        Language.bind (from_label number body)
          fun part => some (block part ⨾ Statement.loop body ⨾ Body.skip)
    | Statement.cond _ on_true on_false =>
        first_of (from_label number on_true) (from_label number on_false)
    | Statement.switch _ arms => inside_arms number arms
    | _ => none

  def inside_arms (number : Nat) : Arms → Option Body
    | Arms.arm _ body rest => first_of (from_label number body) (inside_arms number rest)
    | Arms.otherwise body => from_label number body
end

structure Coroutine : Type where
  function : Language.Function
  tag : Place  -- a `u32`
  tag_local : Local
  label_count : Nat

-- Resuming at a tag with no label aborts.
def or_abort : Option Body → Body
  | some body => body
  | none => abort AbortKind.user_abort ⨾ Body.skip

def entries : Body → (label_count : Nat) → Arms
  | _, 0 => Arms.otherwise (or_abort none)
  | body, (Nat.succ number) =>
      Arms.arm [number] (or_abort (from_label number body)) (entries body number)

-- This is what a coroutine means. A backend jumps to the labels instead.
def resumed : Coroutine → Language.Function
  | c =>
      {
        c.function with
          body :=
            Statement.assign c.tag_local (load c.tag)
            ⨾ Statement.switch (copy c.tag_local) (entries c.function.body c.label_count)
            ⨾ Body.skip
      }

-- A local, and the field that keeps it while the coroutine is suspended.
structure Saved : Type where
  «local» : Local
  home : Place

def save : List Saved → (rest : Body) → Body
  | [], rest => rest
  | (first :: others), rest => store first.home (copy first.«local») ⨾ save others rest

def restore : List Saved → (rest : Body) → Body
  | [], rest => rest
  | (first :: others), rest =>
      Statement.assign first.«local» (load first.home) ⨾ restore others rest

-- Returns `value`, and goes on with `rest` at the next resume.
def yield
    : (tag : Place)
      → (number : Nat)
      → List Saved → (value : Operand) → (rest : Body) → Body
  | tag, number, saved, value, rest =>
      save saved
        (store tag (constant (int IntTy.u32) number)
          ⨾ Statement.«return» value
          ⨾ label number
          ⨾ restore saved rest)

end Rattle.Denotation
