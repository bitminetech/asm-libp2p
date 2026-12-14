import X86.Semantics
import Models.PeerFind

namespace Libp2p.PeerFind.X86_64
open X86

def compareAt (base : Val) : Val := base - 31968

def resume (base : Val) : Val := base + 149

def sites : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx), 1⟩),
   ([0x55], ⟨.push .q (.reg .rbp), 1⟩),
   ([0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩),
   ([0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩),
   ([0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩),
   ([0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩),
   ([0x48, 0x83, 0xec, 0x68], ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩),
   ([0x49, 0x89, 0xff], ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩),
   ([0x48, 0x89, 0xf3], ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩),
   ([0x48, 0x8b, 0x2a], ⟨.mov .q (.reg .rbp) (.mem {base := some .rdx}), 3⟩),
   ([0x49, 0x89, 0xce], ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩),
   ([0x4d, 0x8b, 0xa7, 0x30, 0x05, 0x00, 0x00], ⟨.mov .q (.reg .r12) (.mem {base := some .r15, disp := 1328}), 7⟩),
   ([0x4d, 0x01, 0xfc], ⟨.bin .add .q (.reg .r12) (.reg .r15), 3⟩),
   ([0x4d, 0x8b, 0xaf, 0x38, 0x05, 0x00, 0x00], ⟨.mov .q (.reg .r13) (.mem {base := some .r15, disp := 1336}), 7⟩),
   ([0x4d, 0x85, 0xed], ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩),
   ([0x0f, 0x84, 0x82, 0x00, 0x00, 0x00], ⟨.jcc .e 130, 6⟩),
   ([0x41, 0x83, 0x7c, 0x24, 0x04, 0x00], ⟨.bin .cmp .d (.mem {base := some .r12, disp := 4}) (.imm 0), 6⟩),
   ([0x74, 0x6b], ⟨.jcc .e 107, 2⟩),
   ([0x49, 0x8d, 0x7c, 0x24, 0x18], ⟨.lea .q .rdi {base := some .r12, disp := 24}, 5⟩),
   ([0x49, 0x8b, 0x74, 0x24, 0x10], ⟨.mov .q (.reg .rsi) (.mem {base := some .r12, disp := 16}), 5⟩),
   ([0x48, 0x89, 0xda], ⟨.mov .q (.reg .rdx) (.reg .rbx), 3⟩),
   ([0x48, 0x89, 0xe9], ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩),
   ([0x48, 0xc7, 0x44, 0x24, 0x30, 0x30, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 48), 9⟩),
   ([0x48, 0xc7, 0x44, 0x24, 0x20, 0x30, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 48), 9⟩),
   ([0x48, 0xc7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩),
   ([0x48, 0xc7, 0x44, 0x24, 0x38, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩),
   ([0x48, 0x89, 0x74, 0x24, 0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩),
   ([0x48, 0x89, 0x4c, 0x24, 0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩),
   ([0x48, 0xc7, 0x44, 0x24, 0x50, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 0), 9⟩),
   ([0x48, 0x89, 0xfe], ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩),
   ([0x48, 0x8d, 0x7c, 0x24, 0x20], ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48, 0x8d, 0x4c, 0x24, 0x50], ⟨.lea .q .rcx {base := some .rsp, disp := 80}, 5⟩),
   ([0xe8, 0x8b, 0x82, 0xff, 0xff], ⟨.call (.rel (-32117)), 5⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x50], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74, 0x08], ⟨.jcc .e 8, 2⟩),
   ([0x4c, 0x89, 0xe0], ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩),
   ([0x4c, 0x29, 0xf8], ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩),
   ([0xeb, 0x11], ⟨.jmp (.rel 17), 2⟩),
   ([0x49, 0x81, 0xc4, 0xb8, 0x00, 0x00, 0x00], ⟨.bin .add .q (.reg .r12) (.imm 184), 7⟩),
   ([0x49, 0xff, 0xcd], ⟨.un .dec .q (.reg .r13), 3⟩),
   ([0xe9, 0x75, 0xff, 0xff, 0xff], ⟨.jmp (.rel (-139)), 5⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x49, 0x89, 0x06], ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xc4, 0x68], ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩),
   ([0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   ([0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   ([0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   ([0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 33, 36, 43, 46, 52, 58, 60, 65, 70, 73, 76, 85, 94, 103, 112, 117, 122, 131, 134, 139, 144, 149, 154, 157, 159, 162, 165, 167, 174, 177, 182, 184, 187, 189, 193, 195, 197, 199, 201, 202, 203]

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

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 53)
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

theorem call_target (base : Val) : resume base + (-32117#64) = compareAt base := by
  unfold resume compareAt
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.PeerFind.X86_64
