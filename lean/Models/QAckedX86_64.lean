import Models.QStreamOfX86_64
import Models.MplexHeaderX86_64

namespace Libp2p.QAcked.X86_64

open X86
open Libp2p.MplexHeader.X86_64 (rel32)

class Placement where
  delta : Val
  fits : ((delta - 46#64).setWidth 32).signExtend 64 = delta - 46#64

variable [placement : Placement]

def leaf (base : Val) : Val := base + placement.delta
def callDelta : Val := placement.delta - 46#64

def setup : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx), 1⟩),
   ([0x55], ⟨.push .q (.reg .rbp), 1⟩),
   ([0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩),
   ([0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩),
   ([0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩),
   ([0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩),
   ([0x48, 0x83, 0xec, 0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x48, 0x89, 0xfb], ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩),
   ([0x49, 0x89, 0xf4], ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩),
   ([0x48, 0x8b, 0x3b], ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩),
   ([0x48, 0x89, 0x7c, 0x24, 0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x4c, 0x89, 0xe7], ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩),
   ([0x48, 0x8d, 0x74, 0x24, 0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48, 0x8d, 0x54, 0x24, 0x28], ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩)]

def finish : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x44, 0x24, 0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74, 0x1f], ⟨.jcc .e 31, 2⟩),
   ([0x4c, 0x01, 0xe0], ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩),
   ([0x48, 0x8b, 0x88, 0x68, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 360}), 7⟩),
   ([0x48, 0x8b, 0x53, 0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 8}), 4⟩),
   ([0x48, 0x39, 0xca], ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48, 0x0f, 0x47, 0xd1], ⟨.cmov .a .q .rdx (.reg .rcx), 4⟩),
   ([0x48, 0x29, 0xd1], ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩),
   ([0x48, 0x89, 0x88, 0x68, 0x01, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rax, disp := 360}) (.reg .rcx), 7⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xc4, 0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   ([0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   ([0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   ([0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 28, 31, 36, 41, 46, 51, 54, 56, 59, 66, 70, 73, 77, 80, 87, 89, 93, 95, 97, 99, 101, 102, 103]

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

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 34)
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

theorem call_target (base : Val) : base + 46#64 + callDelta = leaf base := by
  simp only [callDelta, leaf, BitVec.add_assoc]
  rw [BitVec.add_comm 46#64, BitVec.sub_add_cancel]

end Libp2p.QAcked.X86_64
