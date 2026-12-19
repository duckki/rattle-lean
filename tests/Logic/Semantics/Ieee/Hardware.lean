-- Ported from rattle/logic/semantics/ieee/tests/src/Hardware.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Ieee.Hardware
open Rattle.Ieee Rattle.Integers

-- Cases.gives accepts all NaNs when the processor produced a NaN.
def gives (f : Rattle.Ieee.Format) (x : Rattle.Ieee.Float) (bits : Nat) : Bool :=
  if nan_bits f bits then is_nan x else to_bits f x == bits

def signed (bits : Nat) := if bits < 2 ^ 63 then ℤ.pos bits else difference bits (2 ^ 64)

-- case f32_agrees
#guard
  Id.run do
    let f := Rattle.Ieee.Format.binary32
    let x := of_bits f
    return [
      gives f (Rattle.Ieee.rem f (x 0x4e90770c) (x 0xc679e6d0)) 0x44c81080,
      gives f (Rattle.Ieee.add f (x 0x80000000) (x 0x3f800001)) 0x3f800001,
      gives f (Rattle.Ieee.add f (x 0xcbfe105e) (x 0xccba9d50)) 0xccfa2168,
      Rattle.Ieee.le (x 0x7f800001) (x 0x1) == false,
      Rattle.Ieee.le (x 0xf63098ae) (x 0x5d3b58b8) == true,
      gives f (Rattle.Ieee.div f (x 0x7f800000) (x 0xc0400000)) 0xff800000,
      gives f (Rattle.Ieee.div f (x 0xd23e213d) (x 0x506266db)) 0xc156fc72,
      Rattle.Ieee.eq (x 0x7f7fffff) (x 0x80800000) == false,
      Rattle.Ieee.eq (x 0xce3aa826) (x 0xeef1ed11) == false,
      gives f (of_int f (signed 0xffffffd7cd1a4cb9)) 0xd220cb97,
      gives f (rounded f (of_bits .binary64 0xc004000000000000)) 0xc0200000,
      gives f (rounded f (of_bits .binary64 0xfa8a300000000000)) 0xff800000,
      gives f (Rattle.Ieee.mul_add f (x 0xff7fffff) (x 0xc0200000) (x 0x3effffff))
        0x7f800000,
      gives f (Rattle.Ieee.mul_add f (x 0x21e6a00) (x 0xf07fa000) (x 0x331e2e98))
        0xa6800000,
      Rattle.Ieee.lt (x 0xc0200000) (x 0x5f000000) == true,
      Rattle.Ieee.lt (x 0xd3c00000) (x 0x2cb80000) == true,
      gives f (Rattle.Ieee.mul f (x 0xbfc00000) (x 0x3effffff)) 0xbf3fffff,
      gives f (Rattle.Ieee.mul f (x 0xbd38f97d) (x 0x49c04109)) 0xc78aea1c,
      gives f (Rattle.Ieee.sqrt f (x 0xffc00000)) 0xffc00000,
      gives f (Rattle.Ieee.sqrt f (x 0x69240000)) 0x544ce665,
      gives f (to_whole .ties_away f (x 0xbf800001)) 0xbf800000,
      gives f (to_whole .ties_away f (x 0x43a2296a)) 0x43a20000,
      gives f (to_whole .ties_even f (x 0x80000001)) 0x80000000,
      gives f (to_whole .ties_even f (x 0x66000000)) 0x66000000,
      gives f (to_whole .toward_negative f (x 0x40400000)) 0x40400000,
      gives f (to_whole .toward_negative f (x 0x3fb9bda2)) 0x3f800000,
      gives f (to_whole .toward_positive f (x 0x800000)) 0x3f800000,
      gives f (to_whole .toward_positive f (x 0x5c080000)) 0x5c080000,
      gives f (to_whole .toward_zero f (x 0xff7fffff)) 0xff7fffff,
      gives f (to_whole .toward_zero f (x 0xbb1ae7f2)) 0x80000000,
      gives f (Rattle.Ieee.sub f (x 0x80000001) (x 0xbf000000)) 0x3f000000,
      gives f (Rattle.Ieee.sub f (x 0xeea1) (x 0x2c3ba000)) 0xac3ba000,
      modulo (to_signed 63 (x 0x7f800001)) (2 ^ 64) == 0x0,
      modulo (to_signed 63 (x 0xad887577)) (2 ^ 64) == 0x0
    ].all
      id

-- case f64_agrees
#guard
  Id.run do
    let f := Rattle.Ieee.Format.binary64
    let x := of_bits f
    return [
      gives f (Rattle.Ieee.rem f (x 0xbe57eba34d93e53a) (x 0xbe4762d3a38884b0))
        0xbe0119f5416c1140,
      gives f (Rattle.Ieee.add f (x 0x8000000000000001) (x 0xfffffffffffff))
        0xffffffffffffe,
      gives f (Rattle.Ieee.add f (x 0x400f000000000000) (x 0x4005800000000000))
        0x401a400000000000,
      Rattle.Ieee.le (x 0x7ff0000000000001) (x 0xc3e0000000000000) == false,
      Rattle.Ieee.le (x 0xdde84509039bcbfd) (x 0x8353d2f284db528e) == true,
      gives f (Rattle.Ieee.div f (x 0x7ff8000000000000) (x 0xbfdfffffffffffff))
        0x7ff8000000000000,
      gives f (Rattle.Ieee.div f (x 0x42b1745e7b6d18bc) (x 0x420d3254f4df0000))
        0x409321695d75699a,
      Rattle.Ieee.eq (x 0x7ff0000000000000) (x 0x7ff8000000000000) == false,
      Rattle.Ieee.eq (x 0xebfe5453f6934db7) (x 0x28eb78fa13f57d41) == false,
      gives f (of_int f (signed 0xffffffffffffffff)) 0xbff0000000000000,
      gives f (rounded f (of_bits .binary32 0xb3800000)) 0xbe70000000000000,
      gives f (rounded f (of_bits .binary32 0x85000000)) 0xb8a0000000000000,
      gives f
        (Rattle.Ieee.mul_add f (x 0xfff0000000000000) (x 0x3ff0000000000000)
          (x 0x8000000000000001))
        0xfff0000000000000,
      gives f
        (Rattle.Ieee.mul_add f (x 0x142c1dc000000) (x 0x2856cd0a0) (x 0x8000000000000000))
        0x0,
      Rattle.Ieee.lt (x 0xc008000000000000) (x 0x3ff0000000000000) == true,
      Rattle.Ieee.lt (x 0x3a9a48f72c5e0e8) (x 0x26d69002de54000) == false,
      gives f (Rattle.Ieee.mul f (x 0xc004000000000000) (x 0x0)) 0x8000000000000000,
      gives f (Rattle.Ieee.mul f (x 0xbf15cde82c5e343d) (x 0xc085cc69e2f61827))
        0x3fadb4d25700c703,
      gives f (Rattle.Ieee.sqrt f (x 0xc004000000000000)) 0xfff8000000000000,
      gives f (Rattle.Ieee.sqrt f (x 0x168b400000000)) 0x1fe2fdffe50aa2bb,
      gives f (to_whole .ties_away f (x 0x800fffffffffffff)) 0x8000000000000000,
      gives f (to_whole .ties_away f (x 0xc08e9486c549bd2c)) 0xc08e980000000000,
      gives f (to_whole .ties_even f (x 0x43e0000000000000)) 0x43e0000000000000,
      gives f (to_whole .ties_even f (x 0x5cd8973e71c47000)) 0x5cd8973e71c47000,
      gives f (to_whole .toward_negative f (x 0x3fdfffffffffffff)) 0x0,
      gives f (to_whole .toward_negative f (x 0xc00b29284d7622dd)) 0xc010000000000000,
      gives f (to_whole .toward_positive f (x 0xfff8000000000000)) 0xfff8000000000000,
      gives f (to_whole .toward_positive f (x 0x8258000000000)) 0x3ff0000000000000,
      gives f (to_whole .toward_zero f (x 0xbff0000000000001)) 0xbff0000000000000,
      gives f (to_whole .toward_zero f (x 0xc0628a3b8545cb5c)) 0xc062800000000000,
      gives f (Rattle.Ieee.sub f (x 0x8000000000000003) (x 0x8000000000000001))
        0x8000000000000002,
      gives f (Rattle.Ieee.sub f (x 0x1db34a0000000000) (x 0x7a5b502000000000))
        0xfa5b502000000000,
      modulo (to_signed 63 (x 0x4008000000000000)) (2 ^ 64) == 0x3,
      modulo (to_signed 63 (x 0x4187e85dc7ae792f)) (2 ^ 64) == 0x2fd0bb8
    ].all
      id
end Tests.Ieee.Hardware
