import Models.PeerTopicAtX86_64
import Reference.FanoutClearTopic

namespace Libp2p.FanoutClearTopic.X86_64

open X86

def leaf (base : Val) : Val := base + (-19072#64)
def resume (base : Val) : Val := base + 60

def memory (r : GPR) (disp : Int := 0) : Operand := .mem {base := some r, disp}

def sites : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx), 1⟩),
   ([0x55], ⟨.push .q (.reg .rbp), 1⟩),
   ([0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩),
   ([0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩),
   ([0x48, 0x83, 0xec, 0x18], ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩),
   ([0x48, 0x89, 0xfb], ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩),
   ([0x4c, 0x8b, 0x2e], ⟨.mov .q (.reg .r13) (memory .rsi), 3⟩),
   ([0x48, 0x8b, 0x6e, 0x08], ⟨.mov .q (.reg .rbp) (memory .rsi 8), 4⟩),
   ([0x48, 0x01, 0xdd], ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩),
   ([0x45, 0x31, 0xe4], ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩),
   ([0x4c, 0x3b, 0xa3, 0x38, 0x05, 0x00, 0x00], ⟨.bin .cmp .q (.reg .r12) (memory .rbx 1336), 7⟩),
   ([0x73, 0x4b], ⟨.jcc .ae 75, 2⟩),
   ([0x4c, 0x89, 0x24, 0x24], ⟨.mov .q (memory .rsp) (.reg .r12), 4⟩),
   ([0x4c, 0x89, 0x6c, 0x24, 0x08], ⟨.mov .q (memory .rsp 8) (.reg .r13), 5⟩),
   ([0x48, 0x89, 0xdf], ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩),
   ([0x48, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩),
   ([0x48, 0x8d, 0x54, 0x24, 0x10], ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩),
   ([0xe8, 0x44, 0xb5, 0xff, 0xff], ⟨.call (.rel (-19132)), 5⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x10], ⟨.mov .q (.reg .rax) (memory .rsp 16), 5⟩),
   ([0x48, 0x01, 0xd8], ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩),
   ([0x48, 0x8b, 0x08], ⟨.mov .q (.reg .rcx) (memory .rax), 3⟩),
   ([0x48, 0xf7, 0xc1, 0x04, 0x00, 0x00, 0x00], ⟨.bin .test .q (.reg .rcx) (.imm 4), 7⟩),
   ([0x74, 0x19], ⟨.jcc .e 25, 2⟩),
   ([0x48, 0x83, 0xe1, 0xfb], ⟨.bin .and .q (.reg .rcx) (.imm (-5)), 4⟩),
   ([0x48, 0x89, 0x08], ⟨.mov .q (memory .rax) (.reg .rcx), 3⟩),
   ([0x48, 0x8b, 0x8d, 0x28, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .rcx) (memory .rbp 296), 7⟩),
   ([0x48, 0x83, 0xe9, 0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48, 0x89, 0x8d, 0x28, 0x01, 0x00, 0x00], ⟨.mov .q (memory .rbp 296) (.reg .rcx), 7⟩),
   ([0x49, 0xff, 0xc4], ⟨.un .inc .q (.reg .r12), 3⟩),
   ([0xeb, 0xac], ⟨.jmp (.rel (-84)), 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xc4, 0x18], ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩),
   ([0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   ([0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 10, 13, 16, 20, 23, 26, 33, 35, 39,
   44, 47, 50, 55, 60, 65, 68, 71, 78, 80, 84, 87, 94, 98,
   105, 108, 110, 112, 116, 118, 120, 121, 122]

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

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 37)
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

theorem call_target (base : Val) : resume base + (-19132#64) = leaf base := by
  unfold resume leaf
  rw [BitVec.add_assoc]
  congr 1

end Libp2p.FanoutClearTopic.X86_64
