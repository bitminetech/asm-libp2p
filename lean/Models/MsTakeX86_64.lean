import X86.Semantics
import Reference.MsTake

namespace Libp2p.MsTake.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x42,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 8}), 4⟩),
   ([0x48,0x01,0xc6], ⟨.bin .add .q (.reg .rsi) (.reg .rax), 3⟩),
   ([0x4c,0x8b,0x4f,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x45,0x31,0xc0], ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩),
   ([0x4c,0x3b,0x42,0x10], ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdx, disp := 16}), 4⟩),
   ([0x0f,0x83,0xaa,0x00,0x00,0x00], ⟨.jcc .ae (170), 6⟩),
   ([0x4c,0x3b,0x0a], ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdx}), 3⟩),
   ([0x0f,0x83,0xa5,0x00,0x00,0x00], ⟨.jcc .ae (165), 6⟩),
   ([0x42,0x0f,0xb6,0x04,0x06], ⟨.movx .zero .d .b .rax (.mem {base := some .rsi, index := some .r8}), 5⟩),
   ([0x42,0x88,0x44,0x0f,0x18], ⟨.mov .b (.mem {base := some .rdi, index := some .r9, disp := 24}) (.reg .rax), 5⟩),
   ([0x49,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩),
   ([0x49,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩),
   ([0x4c,0x89,0x4f,0x08], ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .r9), 4⟩),
   ([0x45,0x31,0xd2], ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x45,0x31,0xdb], ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩),
   ([0x4d,0x39,0xca], ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩),
   ([0x73,0xca], ⟨.jcc .ae (-54), 2⟩),
   ([0x42,0x0f,0xb6,0x44,0x17,0x18], ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, index := some .r10, disp := 24}), 6⟩),
   ([0x49,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .r10) (.imm 1), 4⟩),
   ([0x49,0x83,0xfa,0x0a], ⟨.bin .cmp .q (.reg .r10) (.imm 10), 4⟩),
   ([0x74,0x20], ⟨.jcc .e (32), 2⟩),
   ([0x48,0x3d,0x80,0x00,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 128), 6⟩),
   ([0x72,0x10], ⟨.jcc .b (16), 2⟩),
   ([0x48,0x83,0xe0,0x7f], ⟨.bin .and .q (.reg .rax) (.imm 127), 4⟩),
   ([0x48,0xd3,0xe0], ⟨.shift .shl .q (.reg .rax) .cl, 3⟩),
   ([0x49,0x01,0xc3], ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩),
   ([0x48,0x83,0xc1,0x07], ⟨.bin .add .q (.reg .rcx) (.imm 7), 4⟩),
   ([0xeb,0xd3], ⟨.jmp (.rel (-45)), 2⟩),
   ([0x48,0xd3,0xe0], ⟨.shift .shl .q (.reg .rax) .cl, 3⟩),
   ([0x49,0x01,0xc3], ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩),
   ([0xeb,0x1b], ⟨.jmp (.rel (27)), 2⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x16], ⟨.jcc .e (22), 2⟩),
   ([0x48,0x25,0xfe,0x00,0x00,0x00], ⟨.bin .and .q (.reg .rax) (.imm 254), 6⟩),
   ([0x48,0x3d,0x80,0x00,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 128), 6⟩),
   ([0x75,0x3f], ⟨.jcc .ne (63), 2⟩),
   ([0x49,0x83,0xf9,0x0a], ⟨.bin .cmp .q (.reg .r9) (.imm 10), 4⟩),
   ([0x74,0x81], ⟨.jcc .e (-127), 2⟩),
   ([0xeb,0x37], ⟨.jmp (.rel (55)), 2⟩),
   ([0x4d,0x85,0xdb], ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩),
   ([0x74,0x32], ⟨.jcc .e (50), 2⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x4c,0x29,0xd0], ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x4c,0x39,0xd8], ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x72,0x27], ⟨.jcc .b (39), 2⟩),
   ([0x4d,0x01,0xd3], ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x4d,0x39,0xd9], ⟨.bin .cmp .q (.reg .r9) (.reg .r11), 3⟩),
   ([0x0f,0x82,0x63,0xff,0xff,0xff], ⟨.jcc .b (-157), 6⟩),
   ([0x4c,0x89,0x57,0x10], ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .r10), 4⟩),
   ([0x42,0x0f,0xb6,0x44,0x0f,0x17], ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, index := some .r9, disp := 23}), 6⟩),
   ([0x48,0x83,0xf8,0x0a], ⟨.bin .cmp .q (.reg .rax) (.imm 10), 4⟩),
   ([0x75,0x0b], ⟨.jcc .ne (11), 2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xeb,0x09], ⟨.jmp (.rel (9)), 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xeb,0x05], ⟨.jmp (.rel (5)), 2⟩),
   ([0xb8,0x02,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0x4c,0x89,0x42,0x18], ⟨.mov .q (.mem {base := some .rdx, disp := 24}) (.reg .r8), 4⟩),
   ([0x48,0x89,0x42,0x20], ⟨.mov .q (.mem {base := some .rdx, disp := 32}) (.reg .rax), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 11, 14, 18, 24, 27, 33, 38, 43, 47, 51, 55, 58, 60, 63, 66, 68, 74, 78, 82, 84, 90, 92, 96, 99, 102, 106, 108, 111, 114, 116, 119, 121, 127, 133, 135, 139, 141, 143, 146, 148, 151, 154, 157, 159, 162, 165, 171, 175, 181, 185, 187, 192, 194, 196, 198, 203, 207, 211, 213]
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

end Libp2p.MsTake.X86_64
