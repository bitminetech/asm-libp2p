import Models.ByteComparisonX86_64

namespace Libp2p.MsIs.X86_64

open X86

def callee (base : Val) : Val := base - 26400

def resume (base : Val) : Val := base + 87

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x83, 0xec, 0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x4c, 0x8b, 0x02], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx}), 3⟩),
   ([0x48, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rcx}) (.imm 0), 7⟩),
   ([0x49, 0x81, 0xf8, 0x80, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩),
   ([0x77, 0x40], ⟨.jcc .a 64, 2⟩),
   ([0x4c, 0x8b, 0x4f, 0x10], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x4c, 0x8b, 0x57, 0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x4d, 0x29, 0xca], ⟨.bin .sub .q (.reg .r10) (.reg .r9), 3⟩),
   ([0x48, 0xc7, 0x04, 0x24, 0x88, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp}) (.imm 136), 8⟩),
   ([0x4c, 0x89, 0x4c, 0x24, 0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r9), 5⟩),
   ([0x4c, 0x89, 0x44, 0x24, 0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r8), 5⟩),
   ([0x48, 0xc7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 9⟩),
   ([0x4c, 0x89, 0x54, 0x24, 0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r10), 5⟩),
   ([0x4c, 0x89, 0x44, 0x24, 0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r8), 5⟩),
   ([0x48, 0x89, 0xf2], ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩),
   ([0x48, 0x8d, 0x77, 0x18], ⟨.lea .q .rsi {base := some .rdi, disp := 24}, 4⟩),
   ([0x48, 0x8d, 0x3c, 0x24], ⟨.lea .q .rdi {base := some .rsp}, 4⟩),
   ([0xe8, 0x89, 0x98, 0xff, 0xff], ⟨.call (.rel (-26487)), 5⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xc4, 0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat := [0, 4, 7, 14, 21, 23, 27, 31, 34, 42, 47, 52, 61, 66, 71, 74, 78, 82, 87, 89, 93]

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

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 21)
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

theorem call_target (base : Val) : resume base + (-26487#64) = callee base := by
  unfold resume callee
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.MsIs.X86_64
