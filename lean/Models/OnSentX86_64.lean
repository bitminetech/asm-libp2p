import Models.ConnX86_64

namespace Libp2p.OnSent.X86_64

open X86

def conn (base : Val) : Val := base - 27568

def slot (base : Val) : Val := conn base - 64

instance connectionPlacement : Conn.X86_64.Placement :=
  ⟨-64, by decide +kernel⟩

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x83, 0xec, 0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x48, 0x89, 0x7c, 0x24, 0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48, 0x89, 0x74, 0x24, 0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x48, 0x8d, 0x76, 0x10], ⟨.lea .q .rsi {base := some .rsi, disp := 16}, 4⟩),
   ([0x48, 0x8d, 0x54, 0x24, 0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8, 0x34, 0x94, 0xff, 0xff], ⟨.call (.rel (-27596)), 5⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x30], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74, 0x2a], ⟨.jcc .e 42, 2⟩),
   ([0x48, 0x03, 0x44, 0x24, 0x20], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48, 0x8b, 0x74, 0x24, 0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48, 0x8b, 0x88, 0x90, 0, 0, 0], ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 144}), 7⟩),
   ([0x48, 0x8b, 0x56, 0x18], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48, 0x39, 0xca], ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48, 0x0f, 0x47, 0xd1], ⟨.cmov .a .q .rdx (.reg .rcx), 4⟩),
   ([0x48, 0x29, 0xd1], ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩),
   ([0x48, 0x89, 0x88, 0x90, 0, 0, 0], ⟨.mov .q (.mem {base := some .rax, disp := 144}) (.reg .rcx), 7⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xeb, 5], ⟨.jmp (.rel 5), 2⟩),
   ([0xb8, 2, 0, 0, 0], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0x48, 0x83, 0xc4, 0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat :=
  [0, 4, 9, 14, 18, 23, 28, 33, 36, 38, 43, 48, 55, 59, 62, 66, 69, 76, 78, 80, 85, 89]

def instructions : List Instr := sites.map Prod.snd

def image : List UInt8 := sites.flatMap Prod.fst

def decode (bytes : List UInt8) : Option Instr :=
  (sites.find? fun row => bytes.take row.1.length == row.1).map Prod.snd

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by decide +kernel

def memoryImage (base : Val) (m : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i))

def HasImage (base : Val) (m : Mem) : Prop := memoryImage base m = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem fetch_site (base : Val) (s : Cpu) (i : Fin 22)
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


theorem call_edge (base : Val) : base + 28#64 + (-27596#64) = conn base := by
  unfold conn
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Libp2p.OnSent.X86_64
