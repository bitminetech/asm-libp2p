import Models.StreamX86_64
import Models.MplexHeaderX86_64

namespace Libp2p.AppStream.X86_64

open X86
open Libp2p.MplexHeader.X86_64 (rel32)

class Placement where
  delta : Val
  fits : ((delta - 24#64).setWidth 32).signExtend 64 = delta - 24#64

variable [placement : Placement]

def leaf (base : Val) : Val := base + placement.delta
def callDelta : Val := placement.delta - 24#64

def setup : List (List UInt8 × Instr) :=
  [([0x48, 0x83, 0xec, 0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x48, 0x89, 0x7c, 0x24, 0x20],
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48, 0x89, 0x54, 0x24, 0x28],
    ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩),
   ([0x48, 0x8d, 0x54, 0x24, 0x30],
    ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩)]

def finish : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x7c, 0x24, 0x20],
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48, 0x8b, 0x54, 0x24, 0x28],
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x30],
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74, 0x15], ⟨.jcc .e 21, 2⟩),
   ([0x48, 0x83, 0x7c, 0x07, 0x20, 0x03],
    ⟨.bin .cmp .q (.mem {base := some .rdi, index := some .rax, disp := 32}) (.imm 3), 6⟩),
   ([0x75, 0x0b], ⟨.jcc .ne 11, 2⟩),
   ([0x48, 0xf7, 0x44, 0x07, 0x18, 0x80, 0, 0, 0],
    ⟨.bin .test .q (.mem {base := some .rdi, index := some .rax, disp := 24}) (.imm 128), 9⟩),
   ([0x75, 0x02], ⟨.jcc .ne 2, 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xc4, 0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat := [0, 4, 9, 14, 19, 24, 29, 34, 39, 42, 44, 50, 52, 61, 63, 65, 68, 70, 74]

def sites : List (List UInt8 × Instr) :=
  setup ++ [([0xe8] ++ MplexHeader.X86_64.Placement.bytes32 (callDelta.setWidth 32),
    ⟨.call (.rel callDelta), 5⟩)] ++ finish

def instructions : List Instr := sites.map Prod.snd

def image : List UInt8 := sites.flatMap Prod.fst

def decode (bytes : List UInt8) : Option Instr :=
  match bytes with
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | _ => ((setup ++ finish).find? fun row => bytes.take row.1.length == row.1).map Prod.snd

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
  have join := join_bytes (callDelta.setWidth 32)
  have fit : (callDelta.setWidth 32).signExtend 64 = callDelta := placement.fits
  simp only [offsets, image, instructions, sites, setup, finish, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append, List.drop,
    decode, MplexHeader.X86_64.Placement.bytes32, rel32, join, fit]
  rfl

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def HasImage (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 19)
    (loaded : HasImage base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    fetch base s = some instructions[i.val]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have oi : i.val < offsets.length := i.isLt
  have ii : i.val < instructions.length := i.isLt
  have member : offsets[i.val] ∈ offsets := List.getElem_mem oi
  have byteOffset : (s.rip - base).toNat = offsets[i.val] := by
    simp only [getElem!_pos, oi] at pc
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (inside _ member)
  have decoded := congrArg (fun is : List (Option Instr) => is[i.val]?) image_decode
  simp only [List.getElem?_map, List.getElem?_eq_getElem oi, List.getElem?_eq_getElem ii,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa only [getElem!_pos, ii] using Option.some.inj decoded

theorem call_target (base : Val) : base + 24#64 + callDelta = leaf base := by
  simp only [callDelta, leaf, BitVec.add_assoc]
  rw [BitVec.add_comm 24#64, BitVec.sub_add_cancel]

end Libp2p.AppStream.X86_64
