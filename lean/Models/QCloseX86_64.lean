import Models.QEventX86_64
import Reference.QClose

namespace Libp2p.QClose.X86_64

open X86

def callee (base : Val) : Val := base - 80

def resume (base : Val) : Val := base + 47

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x83, 0xec, 0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩),
   ([0x48, 0x8b, 0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x89, 0x7c, 0x24, 0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdi), 5⟩),
   ([0x48, 0x89, 0x4c, 0x24, 0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩),
   ([0x48, 0xc7, 0x04, 0x24, 7, 0, 0, 0], ⟨.mov .q (.mem {base := some .rsp}) (.imm 7), 8⟩),
   ([0x48, 0xc7, 0x44, 0x24, 8, 32, 0, 0, 0], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 32), 9⟩),
   ([0x48, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩),
   ([0x48, 0x8d, 0x54, 0x24, 16], ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩),
   ([0xe8, 0x81, 0xff, 0xff, 0xff], ⟨.call (.rel (-127)), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75, 20], ⟨.jcc .ne 20, 2⟩),
   ([0x48, 0x8b, 0x54, 0x24, 16], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48, 0x8b, 0x4c, 0x24, 24], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x4c, 0x8b, 0x44, 0x24, 32], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4c, 0x89, 0x44, 0x11, 16],
    ⟨.mov .q (.mem {base := some .rcx, index := some .rdx, disp := 16}) (.reg .r8), 5⟩),
   ([0x48, 0x83, 0xc4, 0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat := [0, 4, 7, 12, 17, 25, 34, 37, 42, 47, 50, 52, 57, 62, 67, 72, 76]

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

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 17)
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

theorem call_target (base : Val) : resume base + (-127#64) = callee base := by
  unfold resume callee
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.QClose.X86_64
