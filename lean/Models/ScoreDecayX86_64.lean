import Requirements.DecayX86_64Equal
import X86.Semantics
import Reference.ScoreDecay

namespace Libp2p.ScoreDecay.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx), 1⟩),
   ([0x55], ⟨.push .q (.reg .rbp), 1⟩),
   ([0x48,0x83,0xec,0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
   ([0x49,0x89,0xf8], ⟨.mov .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x88,0x30,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1328}), 7⟩),
   ([0x4d,0x01,0xc1], ⟨.bin .add .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x4d,0x8b,0x90,0x38,0x05,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 1336}), 7⟩),
   ([0x49,0x8b,0xa8,0x50,0x05,0x00,0x00], ⟨.mov .q (.reg .rbp) (.mem {base := some .r8, disp := 1360}), 7⟩),
   ([0x4c,0x01,0xc5], ⟨.bin .add .q (.reg .rbp) (.reg .r8), 3⟩),
   ([0x4d,0x85,0xd2], ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩),
   ([0x0f,0x84,0xf5,0x00,0x00,0x00], ⟨.jcc .e 245, 6⟩),
   ([0x49,0x8b,0x01], ⟨.mov .q (.reg .rax) (.mem {base := some .r9}), 3⟩),
   ([0x48,0xc1,0xe8,0x20], ⟨.shift .shr .q (.reg .rax) (.imm8 32), 4⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x84,0xc7,0x00,0x00,0x00], ⟨.jcc .e 199, 6⟩),
   ([0x4d,0x8b,0x98,0x40,0x05,0x00,0x00], ⟨.mov .q (.reg .r11) (.mem {base := some .r8, disp := 1344}), 7⟩),
   ([0x4d,0x01,0xc3], ⟨.bin .add .q (.reg .r11) (.reg .r8), 3⟩),
   ([0x49,0x8b,0x98,0x48,0x05,0x00,0x00], ⟨.mov .q (.reg .rbx) (.mem {base := some .r8, disp := 1352}), 7⟩),
   ([0x48,0x85,0xdb], ⟨.bin .test .q (.reg .rbx) (.reg .rbx), 3⟩),
   ([0x0f,0x84,0x91,0x00,0x00,0x00], ⟨.jcc .e 145, 6⟩),
   ([0x49,0x8b,0x03], ⟨.mov .q (.reg .rax) (.mem {base := some .r11}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x75], ⟨.jcc .e 117, 2⟩),
   ([0x49,0x8b,0x43,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 8}), 4⟩),
   ([0x48,0x83,0xe0,0x02], ⟨.bin .and .q (.reg .rax) (.imm 2), 4⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x68], ⟨.jcc .e 104, 2⟩),
   ([0x49,0x8b,0x80,0x98,0x03,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 920}), 7⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x5c], ⟨.jcc .e 92, 2⟩),
   ([0x48,0x8d,0x7d,0x18], ⟨.lea .q .rdi {base := some .rbp, disp := 24}, 4⟩),
   ([0x49,0x8d,0xb3,0x68,0x01,0x00,0x00], ⟨.lea .q .rsi {base := some .r11, disp := 360}, 7⟩),
   ([0x49,0x8d,0x90,0xd0,0x03,0x00,0x00], ⟨.lea .q .rdx {base := some .r8, disp := 976}, 7⟩),
   ([0xe8,0x31,0xff,0xff,0xff], ⟨.call (.rel (-207)), 5⟩),
   ([0x48,0x8d,0x7d,0x20], ⟨.lea .q .rdi {base := some .rbp, disp := 32}, 4⟩),
   ([0x49,0x8d,0xb3,0x80,0x01,0x00,0x00], ⟨.lea .q .rsi {base := some .r11, disp := 384}, 7⟩),
   ([0x49,0x8d,0x90,0xd0,0x03,0x00,0x00], ⟨.lea .q .rdx {base := some .r8, disp := 976}, 7⟩),
   ([0xe8,0x1a,0xff,0xff,0xff], ⟨.call (.rel (-230)), 5⟩),
   ([0x48,0x8d,0x7d,0x28], ⟨.lea .q .rdi {base := some .rbp, disp := 40}, 4⟩),
   ([0x49,0x8d,0xb3,0xb0,0x01,0x00,0x00], ⟨.lea .q .rsi {base := some .r11, disp := 432}, 7⟩),
   ([0x49,0x8d,0x90,0xd0,0x03,0x00,0x00], ⟨.lea .q .rdx {base := some .r8, disp := 976}, 7⟩),
   ([0xe8,0x03,0xff,0xff,0xff], ⟨.call (.rel (-253)), 5⟩),
   ([0x48,0x8d,0x7d,0x30], ⟨.lea .q .rdi {base := some .rbp, disp := 48}, 4⟩),
   ([0x49,0x8d,0xb3,0xc0,0x01,0x00,0x00], ⟨.lea .q .rsi {base := some .r11, disp := 448}, 7⟩),
   ([0x49,0x8d,0x90,0xd0,0x03,0x00,0x00], ⟨.lea .q .rdx {base := some .r8, disp := 976}, 7⟩),
   ([0xe8,0xec,0xfe,0xff,0xff], ⟨.call (.rel (-276)), 5⟩),
   ([0x49,0x81,0xc3,0xc8,0x01,0x00,0x00], ⟨.bin .add .q (.reg .r11) (.imm 456), 7⟩),
   ([0x48,0x83,0xc5,0x40], ⟨.bin .add .q (.reg .rbp) (.imm 64), 4⟩),
   ([0x48,0x83,0xeb,0x01], ⟨.bin .sub .q (.reg .rbx) (.imm 1), 4⟩),
   ([0xe9,0x66,0xff,0xff,0xff], ⟨.jmp (.rel (18446744073709551462#64)), 5⟩),
   ([0x49,0x8d,0xb9,0x80,0x00,0x00,0x00], ⟨.lea .q .rdi {base := some .r9, disp := 128}, 7⟩),
   ([0x49,0x8d,0xb0,0x08,0x04,0x00,0x00], ⟨.lea .q .rsi {base := some .r8, disp := 1032}, 7⟩),
   ([0x49,0x8d,0x90,0xd0,0x03,0x00,0x00], ⟨.lea .q .rdx {base := some .r8, disp := 976}, 7⟩),
   ([0xe8,0xbe,0xfe,0xff,0xff], ⟨.call (.rel (-322)), 5⟩),
   ([0xeb,0x0e], ⟨.jmp (.rel (14)), 2⟩),
   ([0x49,0x8b,0x80,0x48,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 1352}), 7⟩),
   ([0x48,0xc1,0xe0,0x06], ⟨.shift .shl .q (.reg .rax) (.imm8 6), 4⟩),
   ([0x48,0x01,0xc5], ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩),
   ([0x49,0x81,0xc1,0xb8,0x00,0x00,0x00], ⟨.bin .add .q (.reg .r9) (.imm 184), 7⟩),
   ([0x49,0x83,0xea,0x01], ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩),
   ([0xe9,0x02,0xff,0xff,0xff], ⟨.jmp (.rel (18446744073709551362#64)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 1, 2, 6, 9, 16, 19, 26, 33, 36, 39, 45, 48, 52, 55, 61, 68, 71, 78, 81, 87, 90, 93, 95, 99, 103, 106, 108, 115, 118, 120, 124, 131, 138, 143, 147, 154, 161, 166, 170, 177, 184, 189, 193, 200, 207, 212, 219, 223, 227, 232, 239, 246, 253, 258, 260, 267, 271, 274, 281, 285, 290, 292, 296, 297, 298]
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

end Libp2p.ScoreDecay.X86_64
