import X86.Semantics
import Reference.GSAlloc
import Models.HeapFreeX86_64Contract

namespace Libp2p.GSAlloc.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x89,0xf2], ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩),
   ([0x48,0x8b,0x76,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0xb9,0x06,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 6), 5⟩),
   ([0x41,0xb8,0x40,0x00,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 64), 6⟩),
   ([0x4c,0x8d,0x8f,0x68,0x06,0x00,0x00], ⟨.lea .q .r9 {base := some .rdi, disp := 1640}, 7⟩),
   ([0x4c,0x3b,0x87,0xc0,0x05,0x00,0x00], ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, disp := 1472}), 7⟩),
   ([0x0f,0x87,0xde,0x00,0x00,0x00], ⟨.jcc .a 222, 6⟩),
   ([0x4c,0x89,0xc0], ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x48,0x83,0xe8,0x28], ⟨.bin .sub .q (.reg .rax) (.imm 40), 4⟩),
   ([0x48,0x39,0xf0], ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩),
   ([0x73,0x0c], ⟨.jcc .ae 12, 2⟩),
   ([0x48,0xff,0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0x4d,0x01,0xc0], ⟨.bin .add .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x49,0x83,0xc1,0x08], ⟨.bin .add .q (.reg .r9) (.imm 8), 4⟩),
   ([0xeb,0xdb], ⟨.jmp (.rel (-37)), 2⟩),
   ([0x4c,0x89,0xc6], ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩),
   ([0x4d,0x8b,0x11], ⟨.mov .q (.reg .r10) (.mem {base := some .r9}), 3⟩),
   ([0x49,0x83,0xfa,0xff], ⟨.bin .cmp .q (.reg .r10) (.imm (-1)), 4⟩),
   ([0x75,0x19], ⟨.jcc .ne 25, 2⟩),
   ([0x4c,0x3b,0x87,0xc0,0x05,0x00,0x00], ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, disp := 1472}), 7⟩),
   ([0x0f,0x84,0xad,0x00,0x00,0x00], ⟨.jcc .e 173, 6⟩),
   ([0x48,0xff,0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0x4d,0x01,0xc0], ⟨.bin .add .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x49,0x83,0xc1,0x08], ⟨.bin .add .q (.reg .r9) (.imm 8), 4⟩),
   ([0xeb,0xde], ⟨.jmp (.rel (-34)), 2⟩),
   ([0x4c,0x8b,0x9f,0xb8,0x05,0x00,0x00], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 1464}), 7⟩),
   ([0x4d,0x01,0xd3], ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x4c,0x89,0xd8], ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x48,0x83,0xc0,0x10], ⟨.bin .add .q (.reg .rax) (.imm 16), 4⟩),
   ([0x48,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x49,0x01,0xfb], ⟨.bin .add .q (.reg .r11) (.reg .rdi), 3⟩),
   ([0x49,0x8b,0x43,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 8}), 4⟩),
   ([0x49,0x89,0x01], ⟨.mov .q (.mem {base := some .r9}) (.reg .rax), 3⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩),
   ([0x74,0x0e], ⟨.jcc .e 14, 2⟩),
   ([0x4c,0x29,0xd0], ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x4c,0x01,0xd8], ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x48,0xc7,0x40,0x10,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.imm (-1)), 8⟩),
   ([0x48,0x8b,0x42,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 8}), 4⟩),
   ([0x49,0xc7,0x43,0x10,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .r11, disp := 16}) (.imm (-1)), 8⟩),
   ([0x49,0x89,0x43,0x18], ⟨.mov .q (.mem {base := some .r11, disp := 24}) (.reg .rax), 4⟩),
   ([0x49,0xc7,0x43,0x20,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r11, disp := 32}) (.imm 0), 8⟩),
   ([0x49,0x39,0xf0], ⟨.bin .cmp .q (.reg .r8) (.reg .rsi), 3⟩),
   ([0x74,0x3b], ⟨.jcc .e 59, 2⟩),
   ([0x48,0xff,0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   ([0x49,0xd1,0xe8], ⟨.shift .shr .q (.reg .r8) (.imm8 1), 3⟩),
   ([0x49,0x83,0xe9,0x08], ⟨.bin .sub .q (.reg .r9) (.imm 8), 4⟩),
   ([0x4c,0x89,0xd0], ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x4c,0x01,0xc0], ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x49,0x89,0x01], ⟨.mov .q (.mem {base := some .r9}) (.reg .rax), 3⟩),
   ([0x4c,0x89,0xd8], ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x4c,0x01,0xc0], ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x48,0xba,0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .rdx) (.imm 4294967296), 10⟩),
   ([0x48,0x01,0xca], ⟨.bin .add .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48,0x89,0x10], ⟨.mov .q (.mem {base := some .rax}) (.reg .rdx), 3⟩),
   ([0x48,0xc7,0x40,0x08,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.imm (-1)), 8⟩),
   ([0x48,0xc7,0x40,0x10,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.imm (-1)), 8⟩),
   ([0xeb,0xc0], ⟨.jmp (.rel (-64)), 2⟩),
   ([0x49,0x89,0x0b], ⟨.mov .q (.mem {base := some .r11}) (.reg .rcx), 3⟩),
   ([0x48,0x8b,0x87,0xb8,0x07,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1976}), 7⟩),
   ([0x4c,0x01,0xc0], ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x48,0x89,0x87,0xb8,0x07,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 1976}) (.reg .rax), 7⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0x48,0xc7,0x02,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx}) (.imm 0), 7⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 7, 12, 18, 25, 32, 38, 41, 45, 48, 50, 53, 56, 60, 62, 65, 68, 72, 74, 81, 87, 90, 93, 97, 99, 106, 109, 112, 116, 119, 122, 126, 129, 133, 135, 138, 141, 149, 153, 161, 165, 173, 176, 178, 181, 184, 188, 191, 194, 197, 200, 203, 213, 216, 219, 227, 235, 237, 240, 247, 250, 257, 259, 260, 267, 269]
def instructions : List Instr := (sites).map Prod.snd

/-- Match only complete encodings in this program's scoped decode table. -/
def decode (bytes : List UInt8) : Option Instr :=
  ((sites).find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode :
    (offsets).map (fun offset => decode ((image).drop offset)) = (instructions).map some := by
  decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range (image).length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem encoded_extents :
    ((offsets).zip (instructions)).map (fun site => site.1 + site.2.len) =
      (offsets).drop 1 ++ [(image).length] := by decide +kernel

theorem fetch_site (base : Val) (s : Cpu) (i : Nat) (endImage : i < (offsets).length)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i]) :
    fetch base s = some (instructions)[i]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : (offsets)[i] ∈ offsets := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = (offsets)[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) (image_decode)
  have fit : i < (instructions).length := endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

end Libp2p.GSAlloc.X86_64
