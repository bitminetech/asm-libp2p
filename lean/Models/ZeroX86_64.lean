import X86.Semantics
import Models.Zero

namespace Libp2p.Zero.X86_64

open X86

abbrev Site := Fin 27

def image : List UInt8 :=
  [0x48, 0x8b, 0x0f, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x39, 0xd1, 0x72, 0x39, 0x48, 0x29, 0xd1,
   0x4c, 0x8b, 0x47, 0x10, 0x4c, 0x39, 0xc1, 0x72, 0x2d, 0x48, 0x01, 0xd6, 0x31, 0xc0, 0xf6,
   0xc2, 0x07, 0x75, 0x13, 0x49, 0x83, 0xf8, 0x08, 0x72, 0x0d, 0x48, 0x89, 0x06, 0x48, 0x83,
   0xc6, 0x08, 0x49, 0x83, 0xe8, 0x08, 0xeb, 0xed, 0x4d, 0x85, 0xc0, 0x74, 0x0a, 0x88, 0x06,
   0x48, 0xff, 0xc6, 0x49, 0xff, 0xc8, 0xeb, 0xf1, 0xc3, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]

def offsets : List Nat :=
  [0, 3, 7, 10, 12, 15, 19, 22, 24, 27, 29, 32, 34, 38, 40, 43, 47, 51, 53, 56, 58, 60, 63, 66,
   68, 69, 74]

def instructions : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem { base := some .rdi }), 3⟩,
   ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi, disp := 8 }), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩,
   ⟨.jcc .b 57, 2⟩,
   ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 16 }), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩,
   ⟨.jcc .b 45, 2⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .rdx), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .test .b (.reg .rdx) (.imm 7), 3⟩,
   ⟨.jcc .ne 19, 2⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 8), 4⟩,
   ⟨.jcc .b 13, 2⟩,
   ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩,
   ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩,
   ⟨.bin .sub .q (.reg .r8) (.imm 8), 4⟩,
   ⟨.jmp (.rel (-19)), 2⟩,
   ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩,
   ⟨.jcc .e 10, 2⟩,
   ⟨.mov .b (.mem { base := some .rsi }) (.reg .rax), 2⟩,
   ⟨.un .inc .q (.reg .rsi), 3⟩,
   ⟨.un .dec .q (.reg .r8), 3⟩,
   ⟨.jmp (.rel (-15)), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.ret, 1⟩]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x0f :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi }), 3⟩
  | 0x48 :: 0x8b :: 0x57 :: 0x08 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi, disp := 8 }), 4⟩
  | 0x48 :: 0x39 :: 0xd1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
  | 0x72 :: 0x39 :: _ => some ⟨.jcc .b 57, 2⟩
  | 0x48 :: 0x29 :: 0xd1 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩
  | 0x4c :: 0x8b :: 0x47 :: 0x10 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 16 }), 4⟩
  | 0x4c :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩
  | 0x72 :: 0x2d :: _ => some ⟨.jcc .b 45, 2⟩
  | 0x48 :: 0x01 :: 0xd6 :: _ => some ⟨.bin .add .q (.reg .rsi) (.reg .rdx), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xf6 :: 0xc2 :: 0x07 :: _ => some ⟨.bin .test .b (.reg .rdx) (.imm 7), 3⟩
  | 0x75 :: 0x13 :: _ => some ⟨.jcc .ne 19, 2⟩
  | 0x49 :: 0x83 :: 0xf8 :: 0x08 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.imm 8), 4⟩
  | 0x72 :: 0x0d :: _ => some ⟨.jcc .b 13, 2⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
  | 0x48 :: 0x83 :: 0xc6 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩
  | 0x49 :: 0x83 :: 0xe8 :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .r8) (.imm 8), 4⟩
  | 0xeb :: 0xed :: _ => some ⟨.jmp (.rel (-19)), 2⟩
  | 0x4d :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
  | 0x74 :: 0x0a :: _ => some ⟨.jcc .e 10, 2⟩
  | 0x88 :: 0x06 :: _ => some ⟨.mov .b (.mem { base := some .rsi }) (.reg .rax), 2⟩
  | 0x48 :: 0xff :: 0xc6 :: _ => some ⟨.un .inc .q (.reg .rsi), 3⟩
  | 0x49 :: 0xff :: 0xc8 :: _ => some ⟨.un .dec .q (.reg .r8), 3⟩
  | 0xeb :: 0xf1 :: _ => some ⟨.jmp (.rel (-15)), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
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

def sitePC (base : Val) (i : Fin 27) : Val := base + BitVec.ofNat 64 offsets[i.val]

inductive StepAt (base : Val) (site : Fin 27) : Cpu → Cpu → Prop where
  | exec {s} (pc : s.rip = sitePC base site) (running : s.ms = none)
      (fetched : fetch base s = some instructions[site.val]!) :
      StepAt base site s (step instructions[site.val]! s)

inductive Run (base : Val) : List (Fin 27) → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Run base [] s s
  | next {i s t final trail} : StepAt base i s t → Run base trail t final → Run base (i :: trail) s final

end Libp2p.Zero.X86_64
