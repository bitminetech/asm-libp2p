import X86.Semantics
import Models.Copy

namespace Libp2p.Copy.X86_64

open X86

abbrev Site := Fin 54

def image : List UInt8 :=
  [0x4c, 0x8b, 0x57, 0x28, 0x4c, 0x8b, 0x5f, 0x20, 0x48, 0x8b,
   0x47, 0x10, 0x4c, 0x39, 0xd8, 0x72, 0x7e, 0x4c, 0x29, 0xd8,
   0x4c, 0x39, 0xd0, 0x72, 0x76, 0x4c, 0x8b, 0x4f, 0x18, 0x48,
   0x8b, 0x47, 0x08, 0x48, 0x8b, 0x0f, 0x48, 0x85, 0xc9, 0x74,
   0x22, 0x48, 0x83, 0xf9, 0x01, 0x75, 0x66, 0x48, 0x85, 0xc0,
   0x75, 0x61, 0x4d, 0x39, 0xcb, 0x76, 0x0b, 0x4d, 0x89, 0xd8,
   0x4d, 0x29, 0xc8, 0x4d, 0x39, 0xd0, 0x72, 0x51, 0x48, 0x89,
   0xd6, 0x48, 0x8b, 0x47, 0x10, 0x4c, 0x39, 0xc8, 0x72, 0x3f,
   0x4c, 0x29, 0xc8, 0x4c, 0x39, 0xd0, 0x72, 0x37, 0x4c, 0x01,
   0xce, 0x4c, 0x01, 0xda, 0x49, 0x83, 0xfa, 0x08, 0x72, 0x14,
   0x48, 0x8b, 0x0e, 0x48, 0x89, 0x0a, 0x48, 0x83, 0xc6, 0x08,
   0x48, 0x83, 0xc2, 0x08, 0x49, 0x83, 0xea, 0x08, 0xeb, 0xe6,
   0x4d, 0x85, 0xd2, 0x74, 0x0f, 0x8a, 0x0e, 0x88, 0x0a, 0x48,
   0xff, 0xc6, 0x48, 0xff, 0xc2, 0x49, 0xff, 0xca, 0xeb, 0xec,
   0x31, 0xc0, 0xc3, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3, 0xb8,
   0x02, 0x00, 0x00, 0x00, 0xc3]

def offsets : List Nat :=
  [0, 4, 8, 12, 15, 17, 20, 23, 25, 29,
   33, 36, 39, 41, 45, 47, 50, 52, 55, 57,
   60, 63, 66, 68, 71, 75, 78, 80, 83, 86,
   88, 91, 94, 98, 100, 103, 106, 110, 114, 118,
   120, 123, 125, 127, 129, 132, 135, 138, 140, 142,
   143, 148, 149, 154]

def instructions : List Instr :=
  [⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 40 }), 4⟩,
   ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, disp := 32 }), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 16 }), 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩,
   ⟨.jcc .b 126, 2⟩,
   ⟨.bin .sub .q (.reg .rax) (.reg .r11), 3⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩,
   ⟨.jcc .b 118, 2⟩,
   ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 24 }), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8 }), 4⟩,
   ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi }), 3⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   ⟨.jcc .e 34, 2⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩,
   ⟨.jcc .ne 102, 2⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 97, 2⟩,
   ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩,
   ⟨.jcc .be 11, 2⟩,
   ⟨.mov .q (.reg .r8) (.reg .r11), 3⟩,
   ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩,
   ⟨.bin .cmp .q (.reg .r8) (.reg .r10), 3⟩,
   ⟨.jcc .b 81, 2⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 16 }), 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.jcc .b 63, 2⟩,
   ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩,
   ⟨.jcc .b 55, 2⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩,
   ⟨.bin .add .q (.reg .rdx) (.reg .r11), 3⟩,
   ⟨.bin .cmp .q (.reg .r10) (.imm 8), 4⟩,
   ⟨.jcc .b 20, 2⟩,
   ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩,
   ⟨.mov .q (.mem { base := some .rdx }) (.reg .rcx), 3⟩,
   ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩,
   ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩,
   ⟨.bin .sub .q (.reg .r10) (.imm 8), 4⟩,
   ⟨.jmp (.rel (-26)), 2⟩,
   ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩,
   ⟨.jcc .e 15, 2⟩,
   ⟨.mov .b (.reg .rcx) (.mem { base := some .rsi }), 2⟩,
   ⟨.mov .b (.mem { base := some .rdx }) (.reg .rcx), 2⟩,
   ⟨.un .inc .q (.reg .rsi), 3⟩,
   ⟨.un .inc .q (.reg .rdx), 3⟩,
   ⟨.un .dec .q (.reg .r10), 3⟩,
   ⟨.jmp (.rel (-20)), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 2), 5⟩,
   ⟨.ret, 1⟩]

def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x57 :: 0x28 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 40 }), 4⟩
  | 0x4c :: 0x8b :: 0x5f :: 0x20 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, disp := 32 }), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 16 }), 4⟩
  | 0x4c :: 0x39 :: 0xd8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
  | 0x72 :: 0x7e :: _ => some ⟨.jcc .b 126, 2⟩
  | 0x4c :: 0x29 :: 0xd8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .r11), 3⟩
  | 0x4c :: 0x39 :: 0xd0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩
  | 0x72 :: 0x76 :: _ => some ⟨.jcc .b 118, 2⟩
  | 0x4c :: 0x8b :: 0x4f :: 0x18 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 24 }), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8 }), 4⟩
  | 0x48 :: 0x8b :: 0x0f :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi }), 3⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x74 :: 0x22 :: _ => some ⟨.jcc .e 34, 2⟩
  | 0x48 :: 0x83 :: 0xf9 :: 0x01 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩
  | 0x75 :: 0x66 :: _ => some ⟨.jcc .ne 102, 2⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x75 :: 0x61 :: _ => some ⟨.jcc .ne 97, 2⟩
  | 0x4d :: 0x39 :: 0xcb :: _ => some ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩
  | 0x76 :: 0x0b :: _ => some ⟨.jcc .be 11, 2⟩
  | 0x4d :: 0x89 :: 0xd8 :: _ => some ⟨.mov .q (.reg .r8) (.reg .r11), 3⟩
  | 0x4d :: 0x29 :: 0xc8 :: _ => some ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩
  | 0x4d :: 0x39 :: 0xd0 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.reg .r10), 3⟩
  | 0x72 :: 0x51 :: _ => some ⟨.jcc .b 81, 2⟩
  | 0x48 :: 0x89 :: 0xd6 :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩
  | 0x4c :: 0x39 :: 0xc8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩
  | 0x72 :: 0x3f :: _ => some ⟨.jcc .b 63, 2⟩
  | 0x4c :: 0x29 :: 0xc8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩
  | 0x72 :: 0x37 :: _ => some ⟨.jcc .b 55, 2⟩
  | 0x4c :: 0x01 :: 0xce :: _ => some ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩
  | 0x4c :: 0x01 :: 0xda :: _ => some ⟨.bin .add .q (.reg .rdx) (.reg .r11), 3⟩
  | 0x49 :: 0x83 :: 0xfa :: 0x08 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.imm 8), 4⟩
  | 0x72 :: 0x14 :: _ => some ⟨.jcc .b 20, 2⟩
  | 0x48 :: 0x8b :: 0x0e :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x89 :: 0x0a :: _ => some ⟨.mov .q (.mem { base := some .rdx }) (.reg .rcx), 3⟩
  | 0x48 :: 0x83 :: 0xc6 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩
  | 0x48 :: 0x83 :: 0xc2 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩
  | 0x49 :: 0x83 :: 0xea :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .r10) (.imm 8), 4⟩
  | 0xeb :: 0xe6 :: _ => some ⟨.jmp (.rel (-26)), 2⟩
  | 0x4d :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
  | 0x74 :: 0x0f :: _ => some ⟨.jcc .e 15, 2⟩
  | 0x8a :: 0x0e :: _ => some ⟨.mov .b (.reg .rcx) (.mem { base := some .rsi }), 2⟩
  | 0x88 :: 0x0a :: _ => some ⟨.mov .b (.mem { base := some .rdx }) (.reg .rcx), 2⟩
  | 0x48 :: 0xff :: 0xc6 :: _ => some ⟨.un .inc .q (.reg .rsi), 3⟩
  | 0x48 :: 0xff :: 0xc2 :: _ => some ⟨.un .inc .q (.reg .rdx), 3⟩
  | 0x49 :: 0xff :: 0xca :: _ => some ⟨.un .dec .q (.reg .r10), 3⟩
  | 0xeb :: 0xec :: _ => some ⟨.jmp (.rel (-20)), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | _ => none

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

/-- The candidate image must be present in memory at the function's entry. -/
def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem encoded_extents :
    (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
      offsets.drop 1 ++ [image.length] := by decide +kernel

theorem fetch_site (base : Val) (s : Cpu) (i : Nat) (endImage : i < offsets.length)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offsets[i]) :
    fetch base s = some instructions[i]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : offsets[i] ∈ offsets := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = offsets[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) image_decode
  have fit : i < instructions.length := endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

def sitePC (base : Val) (i : Fin 54) : Val := base + BitVec.ofNat 64 offsets[i.val]

inductive StepAt (base : Val) (site : Fin 54) : Cpu → Cpu → Prop where
  | exec {s} (pc : s.rip = sitePC base site) (running : s.ms = none)
      (fetched : fetch base s = some instructions[site.val]!) :
      StepAt base site s (step instructions[site.val]! s)

inductive Run (base : Val) : List (Fin 54) → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Run base [] s s
  | next {i s t final trail} : StepAt base i s t → Run base trail t final → Run base (i :: trail) s final

end Libp2p.Copy.X86_64
