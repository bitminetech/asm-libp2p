import Models.VarintPutX86_64

namespace Libp2p.MplexHeader.X86_64

open X86

def image : List UInt8 :=
  [0x48, 0x83, 0xec, 0x18, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24, 0x08,
   0xe8, 0xee, 0xa0, 0xff, 0xff, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x74, 0x24, 0x08,
   0x48, 0x83, 0xc7, 0x08, 0x48, 0x83, 0xc6, 0x18, 0xe8, 0xd8, 0xa0, 0xff, 0xff,
   0x48, 0x83, 0xc4, 0x18, 0xc3]

def rel32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: n :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x89 :: 0x3c :: 0x24 :: _ => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩
  | 0x48 :: 0x89 :: 0x74 :: 0x24 :: n :: _ =>
      some ⟨.mov .q (.mem {base := some .rsp, disp := n.toBitVec.signExtend 64}) (.reg .rsi), 5⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x48 :: 0x8b :: 0x3c :: 0x24 :: _ => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩
  | 0x48 :: 0x8b :: 0x74 :: 0x24 :: n :: _ =>
      some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := n.toBitVec.signExtend 64}), 5⟩
  | 0x48 :: 0x83 :: 0xc7 :: n :: _ => some ⟨.bin .add .q (.reg .rdi) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x83 :: 0xc6 :: n :: _ => some ⟨.bin .add .q (.reg .rsi) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x83 :: 0xc4 :: n :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def offsets : List Nat := [0, 4, 8, 13, 18, 22, 27, 31, 35, 40, 44]

def instructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩,
   ⟨.call (.rel (-0x5f12)), 5⟩,
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩,
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩,
   ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩,
   ⟨.call (.rel (-0x5f28)), 5⟩, ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩, ⟨.ret, 1⟩]

def writer (base : Val) : Val := base - 0x5f00

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def loaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem image_decode : offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

theorem encoded_extents :
    (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
      offsets.drop 1 ++ [image.length] := by decide +kernel

theorem fetch_site (base : Val) (s : Cpu) (i : Nat) (endImage : i < offsets.length)
    (present : loaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offsets[i]) :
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
  rw [byteOffset, if_pos member, present]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

theorem call_targets (base : Val) :
    base + 18#64 + (-0x5f12) = writer base ∧ base + 40#64 + (-0x5f28) = writer base := by
  constructor <;> simp only [writer, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl

def observe (s : Cpu) (i : Instr) : VarintPut.X86_64.Observation :=
  match i.op with
  | .call _ => ⟨s.rip, i.len, none, some (s.regs.rsp - 8, 8)⟩
  | _ => VarintPut.X86_64.observe s i

end Libp2p.MplexHeader.X86_64
