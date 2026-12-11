import Models.VarintPutX86_64

namespace Libp2p.MplexHeader.X86_64

open X86

/-- The actual writer entry relative to the wrapper entry. Each encoded call
has its own signed displacement from the end of that instruction. -/
class Placement where
  delta : Val
  firstFits : ((delta - 18#64).setWidth 32).signExtend 64 = delta - 18#64
  secondFits : ((delta - 40#64).setWidth 32).signExtend 64 = delta - 40#64
  firstReturnOutside : (18#64 - delta).toNat ∉ VarintPut.X86_64.offsets
  secondReturnOutside : (40#64 - delta).toNat ∉ VarintPut.X86_64.offsets

namespace Placement

def writer (p : Placement) (base : Val) : Val := base + p.delta

def first (p : Placement) : Val := p.delta - 18#64

def second (p : Placement) : Val := p.delta - 40#64

def bytes32 (word : BitVec 32) : List UInt8 :=
  [UInt8.ofBitVec (word.extractLsb' 0 8), UInt8.ofBitVec (word.extractLsb' 8 8),
   UInt8.ofBitVec (word.extractLsb' 16 8), UInt8.ofBitVec (word.extractLsb' 24 8)]

def image (p : Placement) : List UInt8 :=
  [0x48, 0x83, 0xec, 0x18, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24, 0x08, 0xe8] ++
  bytes32 (p.first.setWidth 32) ++
  [0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x74, 0x24, 0x08, 0x48, 0x83, 0xc7, 0x08,
   0x48, 0x83, 0xc6, 0x18, 0xe8] ++
  bytes32 (p.second.setWidth 32) ++ [0x48, 0x83, 0xc4, 0x18, 0xc3]

end Placement

instance fixedPlacement : Placement := ⟨-0x5f00, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def fixedImage : List UInt8 :=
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

variable [placement : Placement]

def image : List UInt8 := placement.image

def instructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩,
   ⟨.call (.rel placement.first), 5⟩,
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩,
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩,
   ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩,
   ⟨.call (.rel placement.second), 5⟩, ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩, ⟨.ret, 1⟩]

def writer (base : Val) : Val := placement.writer base

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def loaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

omit placement in
private theorem join_bytes (word : BitVec 32) :
    word.extractLsb' 24 8 ++ word.extractLsb' 16 8 ++ word.extractLsb' 8 8 ++
      word.extractLsb' 0 8 = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> rename_i h0
  · simp [h0]
  · split <;> rename_i h1
    · simp only [h1, decide_true, Bool.true_and]
      congr 1
      omega
    · split <;> rename_i h2
      · simp only [h2, decide_true, Bool.true_and]
        congr 1
        omega
      · simp only [show bit - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]
        congr 1
        omega

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  simp only [offsets, image, Placement.image, Placement.bytes32, instructions, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.drop, decode, rel32,
    join_bytes]
  have firstFits : (placement.first.setWidth 32).signExtend 64 = placement.first := placement.firstFits
  have secondFits : (placement.second.setWidth 32).signExtend 64 = placement.second := placement.secondFits
  rw [firstFits, secondFits]
  rfl

theorem encoded_extents :
    (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
      offsets.drop 1 ++ [image.length] := rfl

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
    base + 18#64 + placement.first = writer base ∧ base + 40#64 + placement.second = writer base := by
  constructor
  · simp only [Placement.first, writer, Placement.writer, BitVec.add_assoc]
    rw [BitVec.add_comm 18#64, BitVec.sub_add_cancel]
  · simp only [Placement.second, writer, Placement.writer, BitVec.add_assoc]
    rw [BitVec.add_comm 40#64, BitVec.sub_add_cancel]

theorem relative_continuation (base offset : Val) :
    base + offset - writer base = offset - placement.delta := by
  simp only [writer, Placement.writer, BitVec.sub_eq_add_neg, BitVec.neg_add]
  rw [BitVec.add_comm base offset, BitVec.add_assoc offset base,
    ← BitVec.add_assoc base (-base), BitVec.add_right_neg, BitVec.zero_add]

omit placement in
theorem fixed_image : @image fixedPlacement = fixedImage := by decide +kernel

def observe (s : Cpu) (i : Instr) : VarintPut.X86_64.Observation :=
  match i.op with
  | .call _ => ⟨s.rip, i.len, none, some (s.regs.rsp - 8, 8)⟩
  | _ => VarintPut.X86_64.observe s i

end Libp2p.MplexHeader.X86_64
