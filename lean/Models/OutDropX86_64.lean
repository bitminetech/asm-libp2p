import Models.CopyX86_64
import Reference.OutDrop

namespace Libp2p.OutDrop.X86_64

open X86

def callee (base : Val) : Val := base - 47888

def resume (base : Val) : Val := base + 99

def sites : List (List UInt8 × Instr) :=
  [([0x4c, 0x8b, 0x07], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩),
   ([0x4c, 0x8b, 0x0e], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩),
   ([0x49, 0x81, 0xf9, 0x00, 0x03, 0x00, 0x00], ⟨.bin .cmp .q (.reg .r9) (.imm 768), 7⟩),
   ([0x77, 0x6b], ⟨.jcc .a 107, 2⟩),
   ([0x4d, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x77, 0x66], ⟨.jcc .a 102, 2⟩),
   ([0x48, 0x83, 0xec, 0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x4d, 0x29, 0xc1], ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x48, 0x89, 0x74, 0x24, 0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩),
   ([0x4c, 0x89, 0x4c, 0x24, 0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩),
   ([0x48, 0xc7, 0x04, 0x24, 0x01, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp}) (.imm 1), 8⟩),
   ([0x48, 0xc7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩),
   ([0x48, 0xc7, 0x44, 0x24, 0x10, 0x00, 0x03, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 768), 9⟩),
   ([0x4c, 0x89, 0x44, 0x24, 0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩),
   ([0x48, 0xc7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩),
   ([0x4c, 0x89, 0x4c, 0x24, 0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r9), 5⟩),
   ([0x48, 0x8d, 0x56, 0x08], ⟨.lea .q .rdx {base := some .rsi, disp := 8}, 4⟩),
   ([0x48, 0x8d, 0x74, 0x24, 0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩),
   ([0x48, 0x89, 0xe7], ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩),
   ([0xe8, 0x8d, 0x44, 0xff, 0xff], ⟨.call (.rel (-47987)), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75, 0x0d], ⟨.jcc .ne 13, 2⟩),
   ([0x4c, 0x8b, 0x44, 0x24, 0x38], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x4c, 0x8b, 0x4c, 0x24, 0x40], ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x4d, 0x89, 0x08], ⟨.mov .q (.mem {base := some .r8}) (.reg .r9), 3⟩),
   ([0x48, 0x83, 0xc4, 0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat := [0, 3, 6, 13, 15, 18, 20, 24, 27, 32, 37, 45, 54, 63, 68, 77, 82, 86, 91, 94, 99, 102, 104, 109, 114, 117, 121, 122, 127]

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

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 29)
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

theorem call_target (base : Val) : resume base + (-47987#64) = callee base := by
  unfold resume callee
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.OutDrop.X86_64
