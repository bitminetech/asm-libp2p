import Models.PartialFlagsX86_64
import Models.TopicAtX86_64
import Reference.SendsPartial

namespace Libp2p.SendsPartial.X86_64

open X86

def flagsEntry (base : Val) : Val := base - 208
def topicEntry (base : Val) : Val := base - 23008
def flagsResume (base : Val) : Val := base + 28
def topicResume (base : Val) : Val := base + 51

def stack (disp : Int := 0) : Operand := .mem {base := some .rsp, disp}

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x83, 0xec, 0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩),
   ([0x48, 0x89, 0x3c, 0x24], ⟨.mov .q (stack 0) (.reg .rdi), 4⟩),
   ([0x48, 0x89, 0x74, 0x24, 8], ⟨.mov .q (stack 8) (.reg .rsi), 5⟩),
   ([0x48, 0x89, 0x54, 0x24, 16], ⟨.mov .q (stack 16) (.reg .rdx), 5⟩),
   ([0x48, 0x8d, 0x54, 0x24, 24], ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩),
   ([0xe8, 0x14, 0xff, 0xff, 0xff], ⟨.call (.rel (-236)), 5⟩),
   ([0x48, 0x8b, 0x3c, 0x24], ⟨.mov .q (.reg .rdi) (stack 0), 4⟩),
   ([0x48, 0x8b, 0x74, 0x24, 8], ⟨.mov .q (.reg .rsi) (stack 8), 5⟩),
   ([0x48, 0x83, 0xc6, 8], ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩),
   ([0x48, 0x8d, 0x54, 0x24, 32], ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩),
   ([0xe8, 0xed, 0xa5, 0xff, 0xff], ⟨.call (.rel (-23059)), 5⟩),
   ([0x48, 0x8b, 0x44, 0x24, 32], ⟨.mov .q (.reg .rax) (stack 32), 5⟩),
   ([0x48, 0x03, 0x04, 0x24], ⟨.bin .add .q (.reg .rax) (stack 0), 4⟩),
   ([0x48, 0x8b, 0x40, 8], ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 8}), 4⟩),
   ([0x48, 0xc1, 0xe8, 2], ⟨.shift .shr .q (.reg .rax) (.imm8 2), 4⟩),
   ([0x48, 0x8b, 0x4c, 0x24, 24], ⟨.mov .q (.reg .rcx) (stack 24), 5⟩),
   ([0x48, 0xd1, 0xe9], ⟨.shift .shr .q (.reg .rcx) (.imm8 1), 3⟩),
   ([0x48, 0x21, 0xc8], ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x83, 0xe0, 1], ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩),
   ([0x48, 0x8b, 0x54, 0x24, 16], ⟨.mov .q (.reg .rdx) (stack 16), 5⟩),
   ([0x48, 0x89, 2], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xc4, 0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat :=
  [0, 4, 8, 13, 18, 23, 28, 32, 37, 41, 46, 51, 56, 60, 64, 68, 73,
   76, 79, 82, 87, 90, 92, 96]

def instructions : List Instr := sites.map Prod.snd

def image : List UInt8 := sites.flatMap Prod.fst

def decode (bytes : List UInt8) : Option Instr :=
  (sites.find? fun row => bytes.take row.1.length == row.1).map Prod.snd

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def HasImage (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 24)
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

theorem flags_target (base : Val) : flagsResume base + (-236#64) = flagsEntry base := by
  unfold flagsResume flagsEntry
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem topic_target (base : Val) : topicResume base + (-23059#64) = topicEntry base := by
  unfold topicResume topicEntry
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.SendsPartial.X86_64
