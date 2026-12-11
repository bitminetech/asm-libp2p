import X86.Semantics
import Reference.ByteEquality

namespace Libp2p.ByteEquality.X86_64

open X86

abbrev Site := Fin 38

def image : List UInt8 :=
  [0x4c, 0x8b, 0x07, 0x4c, 0x8b, 0x4f, 0x08, 0x4d, 0x39, 0xc8, 0x72, 0x5b, 0x4d, 0x29, 0xc8, 0x4c,
   0x8b, 0x57, 0x20, 0x4d, 0x39, 0xd0, 0x72, 0x4f, 0x4c, 0x01, 0xce, 0x4c, 0x8b, 0x47, 0x10, 0x4c,
   0x8b, 0x4f, 0x18, 0x4d, 0x39, 0xc8, 0x72, 0x3f, 0x4d, 0x29, 0xc8, 0x4d, 0x39, 0xd0, 0x72, 0x37,
   0x4c, 0x01, 0xca, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0x4d, 0x85, 0xd2, 0x74, 0x15, 0x44, 0x0f,
   0xb6, 0x0e, 0x44, 0x32, 0x0a, 0x45, 0x09, 0xc8, 0x48, 0xff, 0xc6, 0x48, 0xff, 0xc2, 0x49, 0xff,
   0xca, 0xeb, 0xe6, 0x31, 0xc0, 0x45, 0x85, 0xc0, 0x0f, 0x94, 0xc0, 0x48, 0x89, 0x01, 0x45, 0x31,
   0xc0, 0x45, 0x31, 0xc9, 0x31, 0xc0, 0xc3, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]

def offsets : List Nat :=
  [0, 3, 7, 10, 12, 15, 19, 22, 24, 27, 31, 35, 38, 40, 43, 46,
   48, 51, 54, 57, 60, 62, 66, 69, 72, 75, 78, 81, 83, 85, 88, 91,
   94, 97, 100, 102, 103, 108]

def instructions : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩,
   ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 8 }), 4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩,
   ⟨.jcc .b 91, 2⟩,
   ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩,
   ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 32 }), 4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.reg .r10), 3⟩,
   ⟨.jcc .b 79, 2⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩,
   ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 16 }), 4⟩,
   ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 24 }), 4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩,
   ⟨.jcc .b 63, 2⟩,
   ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩,
   ⟨.bin .cmp .q (.reg .r8) (.reg .r10), 3⟩,
   ⟨.jcc .b 55, 2⟩,
   ⟨.bin .add .q (.reg .rdx) (.reg .r9), 3⟩,
   ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩,
   ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩,
   ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩,
   ⟨.jcc .e 21, 2⟩,
   ⟨.movx .zero .d .b .r9 (.mem { base := some .rsi }), 4⟩,
   ⟨.bin .xor .b (.reg .r9) (.mem { base := some .rdx }), 3⟩,
   ⟨.bin .or .d (.reg .r8) (.reg .r9), 3⟩,
   ⟨.un .inc .q (.reg .rsi), 3⟩,
   ⟨.un .inc .q (.reg .rdx), 3⟩,
   ⟨.un .dec .q (.reg .r10), 3⟩,
   ⟨.jmp (.rel (-26)), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .test .d (.reg .r8) (.reg .r8), 3⟩,
   ⟨.setcc .e (.reg .rax), 3⟩,
   ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩,
   ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩,
   ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.ret, 1⟩]

def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x07 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
  | 0x4c :: 0x8b :: 0x4f :: 0x08 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 8 }), 4⟩
  | 0x4d :: 0x39 :: 0xc8 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩
  | 0x72 :: 0x5b :: _ => some ⟨.jcc .b 91, 2⟩
  | 0x4d :: 0x29 :: 0xc8 :: _ => some ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩
  | 0x4c :: 0x8b :: 0x57 :: 0x20 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 32 }), 4⟩
  | 0x4d :: 0x39 :: 0xd0 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.reg .r10), 3⟩
  | 0x72 :: 0x4f :: _ => some ⟨.jcc .b 79, 2⟩
  | 0x4c :: 0x01 :: 0xce :: _ => some ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩
  | 0x4c :: 0x8b :: 0x47 :: 0x10 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 16 }), 4⟩
  | 0x4c :: 0x8b :: 0x4f :: 0x18 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 24 }), 4⟩
  | 0x72 :: 0x3f :: _ => some ⟨.jcc .b 63, 2⟩
  | 0x72 :: 0x37 :: _ => some ⟨.jcc .b 55, 2⟩
  | 0x4c :: 0x01 :: 0xca :: _ => some ⟨.bin .add .q (.reg .rdx) (.reg .r9), 3⟩
  | 0x45 :: 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
  | 0x45 :: 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
  | 0x4d :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
  | 0x74 :: 0x15 :: _ => some ⟨.jcc .e 21, 2⟩
  | 0x44 :: 0x0f :: 0xb6 :: 0x0e :: _ => some ⟨.movx .zero .d .b .r9 (.mem { base := some .rsi }), 4⟩
  | 0x44 :: 0x32 :: 0x0a :: _ => some ⟨.bin .xor .b (.reg .r9) (.mem { base := some .rdx }), 3⟩
  | 0x45 :: 0x09 :: 0xc8 :: _ => some ⟨.bin .or .d (.reg .r8) (.reg .r9), 3⟩
  | 0x48 :: 0xff :: 0xc6 :: _ => some ⟨.un .inc .q (.reg .rsi), 3⟩
  | 0x48 :: 0xff :: 0xc2 :: _ => some ⟨.un .inc .q (.reg .rdx), 3⟩
  | 0x49 :: 0xff :: 0xca :: _ => some ⟨.un .dec .q (.reg .r10), 3⟩
  | 0xeb :: 0xe6 :: _ => some ⟨.jmp (.rel (-26)), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x45 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .d (.reg .r8) (.reg .r8), 3⟩
  | 0x0f :: 0x94 :: 0xc0 :: _ => some ⟨.setcc .e (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0x01 :: _ => some ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩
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

def sitePC (base : Val) (i : Fin 38) : Val := base + BitVec.ofNat 64 offsets[i.val]

inductive StepAt (base : Val) (site : Fin 38) : Cpu → Cpu → Prop where
  | exec {s} (pc : s.rip = sitePC base site) (running : s.ms = none)
      (fetched : fetch base s = some instructions[site.val]!) :
      StepAt base site s (step instructions[site.val]! s)

inductive Run (base : Val) : List (Fin 38) → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Run base [] s s
  | next {i s t final trail} : StepAt base i s t → Run base trail t final → Run base (i :: trail) s final

end Libp2p.ByteEquality.X86_64
