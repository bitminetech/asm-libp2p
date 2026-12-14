import X86.Semantics
import Reference.QEvDrop

namespace Libp2p.QEvDrop.X86_64

open X86

def callee (base : Val) : Val := base - 81696

def resume (base : Val) : Val := base + 105

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x83, 0xec, 0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48, 0x8b, 0x36], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x8b, 0x57, 0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x31, 0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48, 0x85, 0xf6], ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩),
   ([0x74, 0x0f], ⟨.jcc .e 15, 2⟩),
   ([0x48, 0x39, 0xd1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩),
   ([0x73, 0x0a], ⟨.jcc .ae 10, 2⟩),
   ([0x48, 0x03, 0x4c, 0x0f, 0x18],
    ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rdi, index := some .rcx, disp := 24}), 5⟩),
   ([0x48, 0xff, 0xce], ⟨.un .dec .q (.reg .rsi), 3⟩),
   ([0xeb, 0xec], ⟨.jmp (.rel (-20)), 2⟩),
   ([0x48, 0x29, 0xca], ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48, 0x89, 0x57, 0x10], ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rdx), 4⟩),
   ([0x48, 0x83, 0xc1, 0x18], ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩),
   ([0x48, 0xc7, 0x04, 0x24, 1, 0, 0, 0], ⟨.mov .q (.mem {base := some .rsp}) (.imm 1), 8⟩),
   ([0x48, 0xc7, 0x44, 0x24, 8, 0, 0, 0, 0], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩),
   ([0x48, 0xc7, 0x44, 0x24, 16, 24, 0, 4, 0],
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 262168), 9⟩),
   ([0x48, 0x89, 0x4c, 0x24, 24], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩),
   ([0x48, 0xc7, 0x44, 0x24, 32, 24, 0, 0, 0],
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 24), 9⟩),
   ([0x48, 0x89, 0x54, 0x24, 40], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩),
   ([0x48, 0x89, 0xfa], ⟨.mov .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48, 0x89, 0xe7], ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩),
   ([0x48, 0x8d, 0x74, 0x24, 48], ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8, 0x77, 0xc0, 0xfe, 0xff], ⟨.call (.rel (-81801)), 5⟩),
   ([0x48, 0x83, 0xc4, 0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat :=
  [0, 4, 7, 11, 13, 16, 18, 21, 23, 28, 31, 33, 36, 40, 44, 52, 61, 70,
   75, 84, 89, 92, 95, 100, 105, 109]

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

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 26)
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

theorem call_target (base : Val) : resume base + (-81801#64) = callee base := by
  unfold resume callee
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.QEvDrop.X86_64
