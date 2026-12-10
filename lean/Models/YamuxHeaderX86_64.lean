import X86.Semantics

namespace Libp2p.YamuxHeader.X86_64
open X86

/-- Candidate object bytes. Final linked-image correspondence remains separate. -/
def image : List UInt8 :=
  [0x4c,0x8b,0x0f,0x4c,0x8b,0x16,0x4c,0x8b,0x1a,0x48,0x8b,0x09,
   0x41,0xc6,0x00,0x00,0x45,0x88,0x48,0x01,0x66,0x41,0xc1,0xc2,0x08,
   0x66,0x45,0x89,0x50,0x02,0x41,0x0f,0xcb,0x45,0x89,0x58,0x04,
   0x0f,0xc9,0x41,0x89,0x48,0x08,0x31,0xc0,0xc3]

/-- Explicit candidate instruction mapping; its decoder is a separate trust obligation. -/
def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x0f :: _ => some ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩
  | 0x4c :: 0x8b :: 0x16 :: _ => some ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩
  | 0x4c :: 0x8b :: 0x1a :: _ => some ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩
  | 0x48 :: 0x8b :: 0x09 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩
  | 0x41 :: 0xc6 :: 0x00 :: 0x00 :: _ => some ⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩
  | 0x45 :: 0x88 :: 0x48 :: 0x01 :: _ => some ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩
  | 0x66 :: 0x41 :: 0xc1 :: 0xc2 :: 0x08 :: _ => some ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩
  | 0x66 :: 0x45 :: 0x89 :: 0x50 :: 0x02 :: _ => some ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩
  | 0x41 :: 0x0f :: 0xcb :: _ => some ⟨.bswap .d .r11, 3⟩
  | 0x45 :: 0x89 :: 0x58 :: 0x04 :: _ => some ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩
  | 0x0f :: 0xc9 :: _ => some ⟨.bswap .d .rcx, 2⟩
  | 0x41 :: 0x89 :: 0x48 :: 0x08 :: _ => some ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩,
   ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩,
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩,
   ⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩,
   ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩,
   ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩,
   ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩,
   ⟨.bswap .d .r11, 3⟩,
   ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩,
   ⟨.bswap .d .rcx, 2⟩,
   ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, ⟨.ret, 1⟩]

def offsets : List Nat := [0,3,6,9,12,16,20,25,30,33,37,39,43,45]

theorem candidate_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

end Libp2p.YamuxHeader.X86_64
