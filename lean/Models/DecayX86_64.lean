import X86.Semantics
import Models.DecayImage

namespace Libp2p.Decay.X86_64

open X86

def instructions : List Instr :=
  [⟨.vmovsld .q .x1 {base := some .rdi}, 4⟩,
   ⟨.vmovsld .q .x0 {base := some .rsi}, 4⟩,
   ⟨.varith .mul .q .x1 .x0, 4⟩,
   ⟨.vmovsld .q .x2 {base := some .rdx}, 4⟩,
   ⟨.vmovg false .q .x1 .rcx, 5⟩,
   ⟨.mov .q (.reg .rax) (.imm 0x7fffffffffffffff), 10⟩,
   ⟨.bin .and .q (.reg .rcx) (.reg .rax), 3⟩,
   ⟨.vmovg true .q .x3 .rcx, 5⟩,
   ⟨.vcomis false .q .x2 .x3, 4⟩,
   ⟨.jcc .be 4, 2⟩,
   ⟨.vbin .xorpd .x1 .x1, 4⟩,
   ⟨.vmovsst .q {base := some .rdi} .x1, 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 8, 12, 16, 21, 31, 34, 39, 43, 45, 49, 53, 55]

def decode (bytes : List UInt8) : Option Instr :=
  ((encodings.zip instructions).find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

theorem encoded_extents :
    (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
      offsets.drop 1 ++ [image.length] := by
  decide +kernel

end Libp2p.Decay.X86_64
