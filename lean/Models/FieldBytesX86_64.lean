import X86.Semantics
import Reference.FieldBytes

namespace Libp2p.FieldBytes.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x0e], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x01,0xcf], ⟨.bin .add .q (.reg .rdi) (.reg .r9), 3⟩),
   ([0x4c,0x8b,0x56,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0xc7,0xc2,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rdx) (.imm 0), 7⟩),
   ([0x49,0xc7,0xc3,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r11) (.imm 0), 7⟩),
   ([0x49,0x83,0xfa,0x00], ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩),
   ([0x0f,0x84,0x01,0x01,0x00,0x00], ⟨.jcc .e (257), 6⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x49,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.imm 0), 7⟩),
   ([0x4c,0x39,0xd2], ⟨.bin .cmp .q (.reg .rdx) (.reg .r10), 3⟩),
   ([0x0f,0x83,0xe1,0x00,0x00,0x00], ⟨.jcc .ae (225), 6⟩),
   ([0x44,0x0f,0xb6,0x0c,0x17], ⟨.movx .zero .d .b .r9 (.mem {base := some .rdi, index := some .rdx}), 5⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x48,0x83,0xf9,0x3f], ⟨.bin .cmp .q (.reg .rcx) (.imm 63), 4⟩),
   ([0x74,0x1c], ⟨.jcc .e (28), 2⟩),
   ([0x4c,0x89,0xc8], ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x48,0x83,0xe0,0x7f], ⟨.bin .and .q (.reg .rax) (.imm 127), 4⟩),
   ([0x48,0xd3,0xe0], ⟨.shift .shl .q (.reg .rax) .cl, 3⟩),
   ([0x49,0x01,0xc0], ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x49,0x81,0xf9,0x80,0x00,0x00,0x00], ⟨.bin .cmp .q (.reg .r9) (.imm 128), 7⟩),
   ([0x72,0x10], ⟨.jcc .b (16), 2⟩),
   ([0x48,0x83,0xc1,0x07], ⟨.bin .add .q (.reg .rcx) (.imm 7), 4⟩),
   ([0xeb,0xcc], ⟨.jmp (.rel (-52)), 2⟩),
   ([0x49,0x83,0xf9,0x00], ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩),
   ([0x0f,0x85,0xac,0x00,0x00,0x00], ⟨.jcc .ne (172), 6⟩),
   ([0x49,0x83,0xfb,0x00], ⟨.bin .cmp .q (.reg .r11) (.imm 0), 4⟩),
   ([0x75,0x76], ⟨.jcc .ne (118), 2⟩),
   ([0x49,0x83,0xf8,0x08], ⟨.bin .cmp .q (.reg .r8) (.imm 8), 4⟩),
   ([0x0f,0x82,0x9c,0x00,0x00,0x00], ⟨.jcc .b (156), 6⟩),
   ([0x4d,0x89,0xc3], ⟨.mov .q (.reg .r11) (.reg .r8), 3⟩),
   ([0x4d,0x89,0xc1], ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x49,0x83,0xe1,0x07], ⟨.bin .and .q (.reg .r9) (.imm 7), 4⟩),
   ([0x49,0x83,0xf9,0x00], ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩),
   ([0x74,0x94], ⟨.jcc .e (-108), 2⟩),
   ([0x49,0x83,0xf9,0x02], ⟨.bin .cmp .q (.reg .r9) (.imm 2), 4⟩),
   ([0x74,0x8e], ⟨.jcc .e (-114), 2⟩),
   ([0x49,0x83,0xf9,0x01], ⟨.bin .cmp .q (.reg .r9) (.imm 1), 4⟩),
   ([0x74,0x18], ⟨.jcc .e (24), 2⟩),
   ([0x49,0x83,0xf9,0x05], ⟨.bin .cmp .q (.reg .r9) (.imm 5), 4⟩),
   ([0x75,0x7a], ⟨.jcc .ne (122), 2⟩),
   ([0x49,0x29,0xd2], ⟨.bin .sub .q (.reg .r10) (.reg .rdx), 3⟩),
   ([0x49,0x83,0xfa,0x04], ⟨.bin .cmp .q (.reg .r10) (.imm 4), 4⟩),
   ([0x72,0x71], ⟨.jcc .b (113), 2⟩),
   ([0x49,0xc7,0xc2,0x20,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 32), 7⟩),
   ([0xeb,0x10], ⟨.jmp (.rel (16)), 2⟩),
   ([0x49,0x29,0xd2], ⟨.bin .sub .q (.reg .r10) (.reg .rdx), 3⟩),
   ([0x49,0x83,0xfa,0x08], ⟨.bin .cmp .q (.reg .r10) (.imm 8), 4⟩),
   ([0x72,0x5f], ⟨.jcc .b (95), 2⟩),
   ([0x49,0xc7,0xc2,0x40,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 64), 7⟩),
   ([0x49,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.imm 0), 7⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x44,0x0f,0xb6,0x0c,0x17], ⟨.movx .zero .d .b .r9 (.mem {base := some .rdi, index := some .rdx}), 5⟩),
   ([0x49,0xd3,0xe1], ⟨.shift .shl .q (.reg .r9) .cl, 3⟩),
   ([0x4d,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x48,0x83,0xc1,0x08], ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩),
   ([0x4c,0x39,0xd1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r10), 3⟩),
   ([0x75,0xe8], ⟨.jcc .ne (-24), 2⟩),
   ([0xeb,0x1d], ⟨.jmp (.rel (29)), 2⟩),
   ([0x4d,0x89,0xd9], ⟨.mov .q (.reg .r9) (.reg .r11), 3⟩),
   ([0x49,0x83,0xe1,0x07], ⟨.bin .and .q (.reg .r9) (.imm 7), 4⟩),
   ([0x49,0x83,0xf9,0x00], ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩),
   ([0x74,0x10], ⟨.jcc .e (16), 2⟩),
   ([0x49,0x29,0xd2], ⟨.bin .sub .q (.reg .r10) (.reg .rdx), 3⟩),
   ([0x4d,0x39,0xc2], ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩),
   ([0x72,0x1b], ⟨.jcc .b (27), 2⟩),
   ([0x48,0x89,0xd1], ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩),
   ([0x4c,0x01,0xc2], ⟨.bin .add .q (.reg .rdx) (.reg .r8), 3⟩),
   ([0xeb,0x0a], ⟨.jmp (.rel (10)), 2⟩),
   ([0x4c,0x89,0xc1], ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x49,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.imm 0), 7⟩),
   ([0x49,0xc7,0xc2,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 1), 7⟩),
   ([0xeb,0x2c], ⟨.jmp (.rel (44)), 2⟩),
   ([0x49,0xc7,0xc2,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r10) (.imm (-1)), 7⟩),
   ([0xeb,0x07], ⟨.jmp (.rel (7)), 2⟩),
   ([0x49,0xc7,0xc2,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 0), 7⟩),
   ([0x49,0xc7,0xc3,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r11) (.imm 0), 7⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x49,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.imm 0), 7⟩),
   ([0x48,0xc7,0xc2,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rdx) (.imm 0), 7⟩),
   ([0x49,0x83,0xfa,0x01], ⟨.bin .cmp .q (.reg .r10) (.imm 1), 4⟩),
   ([0x75,0x2a], ⟨.jcc .ne (42), 2⟩),
   ([0x4d,0x89,0xd9], ⟨.mov .q (.reg .r9) (.reg .r11), 3⟩),
   ([0x49,0x83,0xe1,0x07], ⟨.bin .and .q (.reg .r9) (.imm 7), 4⟩),
   ([0x49,0x83,0xf9,0x02], ⟨.bin .cmp .q (.reg .r9) (.imm 2), 4⟩),
   ([0x75,0x0d], ⟨.jcc .ne (13), 2⟩),
   ([0x49,0xc1,0xeb,0x03], ⟨.shift .shr .q (.reg .r11) (.imm8 3), 4⟩),
   ([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x49,0x39,0xc3], ⟨.bin .cmp .q (.reg .r11) (.reg .rax), 3⟩),
   ([0x74,0x1e], ⟨.jcc .e (30), 2⟩),
   ([0x4c,0x8b,0x56,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x49,0xc7,0xc3,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r11) (.imm 0), 7⟩),
   ([0xe9,0xac,0xfe,0xff,0xff], ⟨.jmp (.rel (-340)), 5⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x49,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.imm 0), 7⟩),
   ([0x48,0x89,0x0e], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩),
   ([0x4c,0x89,0x46,0x08], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r8), 4⟩),
   ([0x48,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 0), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 10, 17, 24, 28, 34, 41, 48, 51, 57, 62, 66, 70, 72, 75, 79, 82, 85, 92, 94, 98, 100, 104, 110, 114, 116, 120, 126, 129, 132, 136, 140, 142, 146, 148, 152, 154, 158, 160, 163, 167, 169, 176, 178, 181, 185, 187, 194, 201, 208, 213, 216, 219, 223, 227, 230, 232, 234, 237, 241, 245, 247, 250, 253, 255, 258, 261, 263, 266, 273, 280, 282, 289, 291, 298, 305, 312, 319, 326, 330, 332, 335, 339, 343, 345, 349, 353, 356, 358, 362, 369, 374, 381, 388, 391, 395, 402]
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

end Libp2p.FieldBytes.X86_64
