import X86.Semantics
import Reference.StreamOpen

namespace Libp2p.StreamOpen.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x81,0xec,0xe8,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 232), 7⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx), 5⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x89,0x4c,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x4c,0x8b,0x41,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rcx, disp := 8}), 4⟩),
   ([0x49,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.imm 0), 7⟩),
   ([0x49,0xf7,0xc0,0x00,0x04,0x00,0x00], ⟨.bin .test .q (.reg .r8) (.imm 1024), 7⟩),
   ([0x75,0x28], ⟨.jcc .ne 40, 2⟩),
   ([0x4c,0x8b,0x89,0xd0,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 1488}), 7⟩),
   ([0x49,0xc7,0xc2,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 1), 7⟩),
   ([0x49,0xf7,0xc0,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.reg .r8) (.imm 2), 7⟩),
   ([0x74,0x07], ⟨.jcc .e 7, 2⟩),
   ([0x49,0xc7,0xc2,0x02,0x00,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 2), 7⟩),
   ([0x4d,0x01,0xca], ⟨.bin .add .q (.reg .r10) (.reg .r9), 3⟩),
   ([0x4c,0x89,0x91,0xd0,0x05,0x00,0x00], ⟨.mov .q (.mem {base := some .rcx, disp := 1488}) (.reg .r10), 7⟩),
   ([0x4c,0x89,0x4c,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r9), 5⟩),
   ([0x49,0xc7,0xc0,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.imm 1), 7⟩),
   ([0x4c,0x89,0x44,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r8), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x58], ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩),
   ([0xe8,0x53,0xcf,0xfe,0xff], ⟨.call (.rel (-77997)), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x58], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 88}), 5⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x0f,0x84,0x8d,0x01,0x00,0x00], ⟨.jcc .e 397, 6⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x28], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x49,0xc7,0xc1,0x03,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.imm 3), 7⟩),
   ([0x4c,0x89,0x49,0x18], ⟨.mov .q (.mem {base := some .rcx, disp := 24}) (.reg .r9), 4⟩),
   ([0x4d,0x8b,0x48,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x4c,0x89,0x89,0x60,0x01,0x00,0x00], ⟨.mov .q (.mem {base := some .rcx, disp := 352}) (.reg .r9), 7⟩),
   ([0x4d,0x8b,0x48,0x10], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 16}), 4⟩),
   ([0x4c,0x89,0x49,0x30], ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .r9), 4⟩),
   ([0x4d,0x8b,0x48,0x18], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 24}), 4⟩),
   ([0x4c,0x89,0x89,0x20,0x01,0x00,0x00], ⟨.mov .q (.mem {base := some .rcx, disp := 288}) (.reg .r9), 7⟩),
   ([0x4d,0x8b,0x48,0x20], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 32}), 4⟩),
   ([0x4c,0x89,0x89,0x28,0x01,0x00,0x00], ⟨.mov .q (.mem {base := some .rcx, disp := 296}) (.reg .r9), 7⟩),
   ([0x49,0xc7,0xc1,0x13,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.imm 19), 7⟩),
   ([0x4c,0x89,0x4c,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r9), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0x48,0x8d,0x15,0x5f,0xad,0xfe,0xff], ⟨.lea .q .rdx {ripRel := true, disp := -86689}, 7⟩),
   ([0xe8,0x32,0xd5,0xfe,0xff], ⟨.call (.rel (-76494)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75,0x1e], ⟨.jcc .ne 30, 2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0xe8,0x2e,0xd7,0xfe,0xff], ⟨.call (.rel (-75986)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75,0x0a], ⟨.jcc .ne 10, 2⟩),
   ([0x48,0x8b,0x4c,0x24,0x40], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0xe9,0x21,0x01,0x00,0x00], ⟨.jmp (.rel (289)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x40], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x4c,0x8b,0x44,0x24,0x28], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x4d,0x8b,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .r8}), 3⟩),
   ([0x4c,0x89,0x44,0x24,0x60], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r8), 5⟩),
   ([0x49,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.imm 0), 7⟩),
   ([0x4c,0x89,0x4c,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r9), 5⟩),
   ([0x4c,0x89,0x4c,0x24,0x78], ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .r9), 5⟩),
   ([0x4c,0x8b,0x89,0x20,0x01,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 288}), 7⟩),
   ([0x4c,0x89,0x4c,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r9), 5⟩),
   ([0x4d,0x8d,0x88,0xf0,0x05,0x00,0x00], ⟨.lea .q .r9 {base := some .r8, disp := 1520}, 7⟩),
   ([0x4c,0x89,0x4c,0x24,0x68], ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r9), 5⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x88,0xf0,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1520}), 7⟩),
   ([0x4c,0x89,0x4c,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r9), 5⟩),
   ([0x4d,0x8b,0x88,0xf8,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1528}), 7⟩),
   ([0x4c,0x89,0x8c,0x24,0xb0,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 176}) (.reg .r9), 8⟩),
   ([0x4d,0x8b,0x88,0x08,0x06,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1544}), 7⟩),
   ([0x4c,0x89,0x8c,0x24,0xb8,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 184}) (.reg .r9), 8⟩),
   ([0x4d,0x8b,0x88,0xb8,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1464}), 7⟩),
   ([0x4c,0x89,0x8c,0x24,0xc0,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 192}) (.reg .r9), 8⟩),
   ([0x4c,0x8b,0x49,0x18], ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 24}), 4⟩),
   ([0x4c,0x89,0x8c,0x24,0x80,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .r9), 8⟩),
   ([0x4c,0x8b,0x49,0x60], ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 96}), 4⟩),
   ([0x4c,0x89,0x8c,0x24,0x88,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .r9), 8⟩),
   ([0x4c,0x8b,0x49,0x68], ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 104}), 4⟩),
   ([0x4c,0x89,0x8c,0x24,0x90,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.reg .r9), 8⟩),
   ([0x4c,0x8b,0x09], ⟨.mov .q (.reg .r9) (.mem {base := some .rcx}), 3⟩),
   ([0x49,0xc1,0xe1,0x20], ⟨.shift .shl .q (.reg .r9) (.imm8 32), 4⟩),
   ([0x49,0xc1,0xe9,0x20], ⟨.shift .shr .q (.reg .r9) (.imm8 32), 4⟩),
   ([0x4c,0x89,0x8c,0x24,0x98,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 152}) (.reg .r9), 8⟩),
   ([0x4c,0x8b,0x49,0x70], ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 112}), 4⟩),
   ([0x4c,0x89,0x8c,0x24,0xa0,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 160}) (.reg .r9), 8⟩),
   ([0x49,0xc7,0xc2,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r10) (.imm (-1)), 7⟩),
   ([0x4c,0x89,0x94,0x24,0xa8,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 168}) (.reg .r10), 8⟩),
   ([0x49,0xc7,0xc3,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .r11) (.imm 0), 7⟩),
   ([0x4d,0x39,0xd1], ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩),
   ([0x74,0x19], ⟨.jcc .e 25, 2⟩),
   ([0x4c,0x8b,0x9f,0x20,0x05,0x00,0x00], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 1312}), 7⟩),
   ([0x49,0xc7,0xc2,0x70,0x01,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 368), 7⟩),
   ([0x4d,0x0f,0xaf,0xca], ⟨.imulr .q .r9 (.reg .r10) none, 4⟩),
   ([0x4d,0x01,0xcb], ⟨.bin .add .q (.reg .r11) (.reg .r9), 3⟩),
   ([0x49,0x83,0xc3,0x78], ⟨.bin .add .q (.reg .r11) (.imm 120), 4⟩),
   ([0x4c,0x89,0x5c,0x24,0x70], ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .r11), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0xe8,0x4a,0xfa,0xff,0xff], ⟨.call (.rel (-1462)), 5⟩),
   ([0xeb,0x13], ⟨.jmp (.rel (19)), 2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x83,0xc6,0x18], ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩),
   ([0xe8,0x55,0x4b,0xfe,0xff], ⟨.call (.rel (-111787)), 5⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x48,0x8b,0x54,0x24,0x30], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48,0x89,0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩),
   ([0x48,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 0), 7⟩),
   ([0x48,0x81,0xc4,0xe8,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 232), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 12, 17, 22, 25, 30, 33, 37, 44, 51, 53, 60, 67, 74, 76, 83, 86, 93, 98, 105, 110, 115, 120, 125, 130, 133, 139, 144, 149, 154, 157, 164, 168, 172, 179, 183, 187, 191, 198, 202, 209, 216, 221, 226, 233, 238, 241, 243, 248, 253, 258, 261, 263, 268, 273, 278, 283, 286, 291, 294, 299, 306, 311, 316, 323, 328, 335, 340, 343, 350, 355, 362, 370, 377, 385, 392, 400, 404, 412, 416, 424, 428, 436, 439, 443, 447, 455, 459, 467, 474, 482, 489, 492, 494, 501, 508, 512, 515, 519, 524, 529, 534, 536, 541, 546, 550, 555, 562, 567, 570, 577, 584]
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

end Libp2p.StreamOpen.X86_64
