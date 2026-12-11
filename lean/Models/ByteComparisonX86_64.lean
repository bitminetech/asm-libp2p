import Models.ByteComparisonImages
import Models.ByteEqualityX86_64

namespace Libp2p.ByteComparison.X86_64

open X86

abbrev Site := Fin 23

def offsets : List Nat :=
  [0, 4, 8, 12, 15, 17, 20, 24, 26, 29, 31, 35, 39, 41, 44, 46, 48, 51, 53, 58, 60, 65, 69]

def instructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 32 }), 4⟩,
   ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 40 }), 4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩,
   ⟨.jcc .e 43, 2⟩,
   ⟨.mov .q (.reg .r10) (.mem { base := some .rdi }), 3⟩,
   ⟨.bin .sub .q (.reg .r10) (.mem { base := some .rdi, disp := 8 }), 4⟩,
   ⟨.jcc .b 27, 2⟩,
   ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩,
   ⟨.jcc .b 22, 2⟩,
   ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 16 }), 4⟩,
   ⟨.bin .sub .q (.reg .r10) (.mem { base := some .rdi, disp := 24 }), 4⟩,
   ⟨.jcc .b 12, 2⟩,
   ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩,
   ⟨.jcc .b 7, 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩,
   ⟨.jmp (.rel 12), 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.jmp (.rel 5), 2⟩,
   ⟨.call (.rel (-177)), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.ret, 1⟩]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | 0x4c :: 0x8b :: 0x47 :: 0x20 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 32 }), 4⟩
  | 0x4c :: 0x8b :: 0x4f :: 0x28 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 40 }), 4⟩
  | 0x4d :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
  | 0x74 :: 0x2b :: _ => some ⟨.jcc .e 43, 2⟩
  | 0x4c :: 0x8b :: 0x17 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .rdi }), 3⟩
  | 0x4c :: 0x2b :: 0x57 :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .r10) (.mem { base := some .rdi, disp := 8 }), 4⟩
  | 0x72 :: 0x1b :: _ => some ⟨.jcc .b 27, 2⟩
  | 0x4d :: 0x39 :: 0xc2 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩
  | 0x72 :: 0x16 :: _ => some ⟨.jcc .b 22, 2⟩
  | 0x4c :: 0x8b :: 0x57 :: 0x10 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 16 }), 4⟩
  | 0x4c :: 0x2b :: 0x57 :: 0x18 :: _ => some ⟨.bin .sub .q (.reg .r10) (.mem { base := some .rdi, disp := 24 }), 4⟩
  | 0x72 :: 0x0c :: _ => some ⟨.jcc .b 12, 2⟩
  | 0x4d :: 0x39 :: 0xca :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩
  | 0x72 :: 0x07 :: _ => some ⟨.jcc .b 7, 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x89 :: 0x01 :: _ => some ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩
  | 0xeb :: 0x0c :: _ => some ⟨.jmp (.rel 12), 2⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0xeb :: 0x05 :: _ => some ⟨.jmp (.rel 5), 2⟩
  | 0xe8 :: 0x4f :: 0xff :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-177)), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

theorem image_decode :
    offsets.map (fun offset => decode (x86Bytes.drop offset)) = instructions.map some := by
  decide +kernel

theorem encoded_extents :
    (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
      offsets.drop 1 ++ [x86Bytes.length] := by decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range x86Bytes.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = x86Bytes

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

def sitePC (base : Val) (i : Site) : Val := base + BitVec.ofNat 64 offsets[i.val]

def callee (base : Val) : Val := base - 112#64

theorem call_target (base : Val) :
    sitePC base 20 + 5#64 + (-177#64) = callee base := by
  change base + 60#64 + 5#64 + (-177#64) = base - 112#64
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem fetch_site (base : Val) (s : Cpu) (i : Site)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = sitePC base i) :
    fetch base s = some instructions[i.val]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : offsets[i.val] ∈ offsets := List.getElem_mem i.isLt
  have byteOffset : (s.rip - base).toNat = offsets[i.val] := by
    rw [pc, sitePC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i.val]?) image_decode
  have fit : i.val < instructions.length := i.isLt
  have insideOffsets : i.val < offsets.length := i.isLt

  simp only [List.getElem?_map, List.getElem?_eq_getElem insideOffsets, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

end Libp2p.ByteComparison.X86_64
