import X86.Semantics
import Reference.CtlExtensions

namespace Libp2p.CtlExtensions.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x83,0xe0,0x30], ⟨.bin .and .q (.reg .rax) (.imm 48), 4⟩),
   ([0x48,0x83,0xf8,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩),
   ([0x0f,0x85,0x8e,0x01,0x00,0x00], ⟨.jcc .ne (398), 6⟩),
   ([0x48,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 0), 7⟩),
   ([0x4c,0x8b,0x0e], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x01,0xcf], ⟨.bin .add .q (.reg .rdi) (.reg .r9), 3⟩),
   ([0x4c,0x8b,0x56,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0xc7,0xc2,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rdx) (.imm 0), 7⟩),
   ([0x49,0xc7,0xc3,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r11) (.imm 0), 7⟩),
   ([0x49,0x83,0xfa,0x00], ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩),
   ([0x0f,0x84,0x05,0x01,0x00,0x00], ⟨.jcc .e (261), 6⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x49,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.imm 0), 7⟩),
   ([0x4c,0x39,0xd2], ⟨.bin .cmp .q (.reg .rdx) (.reg .r10), 3⟩),
   ([0x0f,0x83,0xe5,0x00,0x00,0x00], ⟨.jcc .ae (229), 6⟩),
   ([0x44,0x0f,0xb6,0x0c,0x17], ⟨.movx .zero .d .b .r9 (.mem {base := some .rdi, index := some .rdx}), 5⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x48,0x83,0xf9,0x3f], ⟨.bin .cmp .q (.reg .rcx) (.imm 63), 4⟩),
   ([0x74,0x20], ⟨.jcc .e (32), 2⟩),
   ([0x4d,0x89,0xca], ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩),
   ([0x49,0x83,0xe2,0x7f], ⟨.bin .and .q (.reg .r10) (.imm 127), 4⟩),
   ([0x49,0xd3,0xe2], ⟨.shift .shl .q (.reg .r10) .cl, 3⟩),
   ([0x4d,0x01,0xd0], ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩),
   ([0x4c,0x8b,0x56,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x49,0x81,0xf9,0x80,0x00,0x00,0x00], ⟨.bin .cmp .q (.reg .r9) (.imm 128), 7⟩),
   ([0x72,0x10], ⟨.jcc .b (16), 2⟩),
   ([0x48,0x83,0xc1,0x07], ⟨.bin .add .q (.reg .rcx) (.imm 7), 4⟩),
   ([0xeb,0xc8], ⟨.jmp (.rel (-56)), 2⟩),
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
   ([0x74,0x90], ⟨.jcc .e (-112), 2⟩),
   ([0x49,0x83,0xf9,0x02], ⟨.bin .cmp .q (.reg .r9) (.imm 2), 4⟩),
   ([0x74,0x8a], ⟨.jcc .e (-118), 2⟩),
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
   ([0x75,0x19], ⟨.jcc .ne (25), 2⟩),
   ([0x49,0x83,0xfb,0x50], ⟨.bin .cmp .q (.reg .r11) (.imm 80), 4⟩),
   ([0x75,0x03], ⟨.jcc .ne (3), 2⟩),
   ([0x48,0x89,0xc8], ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x4c,0x8b,0x56,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x49,0xc7,0xc3,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r11) (.imm 0), 7⟩),
   ([0xe9,0xb9,0xfe,0xff,0xff], ⟨.jmp (.rel (-327)), 5⟩),
   ([0x4c,0x8b,0x4e,0x10], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x83,0xf8,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩),
   ([0x74,0x04], ⟨.jcc .e (4), 2⟩),
   ([0x49,0x83,0xc9,0x40], ⟨.bin .or .q (.reg .r9) (.imm 64), 4⟩),
   ([0x49,0x83,0xc9,0x20], ⟨.bin .or .q (.reg .r9) (.imm 32), 4⟩),
   ([0x4c,0x89,0x4e,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .r9), 4⟩),
   ([0x48,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 0), 7⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0x48,0x89,0xf7], ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩),
   ([0x48,0x83,0xc7,0x20], ⟨.bin .add .q (.reg .rdi) (.imm 32), 4⟩),
   ([0x48,0x83,0xc6,0x18], ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 12, 18, 25, 28, 31, 35, 42, 49, 53, 59, 66, 73, 76, 82, 87, 91, 95, 97, 100, 104, 107, 110, 114, 121, 123, 127, 129, 133, 139, 143, 145, 149, 155, 158, 161, 165, 169, 171, 175, 177, 181, 183, 187, 189, 192, 196, 198, 205, 207, 210, 214, 216, 223, 230, 237, 242, 245, 248, 252, 256, 259, 261, 263, 266, 270, 274, 276, 279, 282, 284, 287, 290, 292, 295, 302, 309, 311, 318, 320, 327, 334, 341, 348, 355, 359, 361, 365, 367, 370, 374, 381, 386, 390, 394, 396, 400, 404, 408, 415, 416, 419, 423]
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

end Libp2p.CtlExtensions.X86_64
