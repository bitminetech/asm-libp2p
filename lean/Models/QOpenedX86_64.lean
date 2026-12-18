import Requirements.QResetX86_64Equal
import Requirements.StreamX86_64Equal
import X86.Semantics
import Reference.QOpened

namespace Libp2p.QOpened.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x81,0xec,0x98,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩),
   ([0x48,0x89,0xf9], ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x89,0xf7], ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩),
   ([0x48,0x89,0xce], ⟨.mov .q (.reg .rsi) (.reg .rcx), 3⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx), 5⟩),
   ([0x4c,0x8b,0x46,0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x4c,0x89,0x44,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .r8), 5⟩),
   ([0x48,0x8b,0x4e,0x20], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x0f,0x84,0xae,0x00,0x00,0x00], ⟨.jcc .e 174, 6⟩),
   ([0x48,0x89,0x4c,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x48], ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x40], ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩),
   ([0xe8,0x07,0xc1,0xfe,0xff], ⟨.call (.rel (-81657)), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x40], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x0f,0x84,0xef,0x00,0x00,0x00], ⟨.jcc .e 239, 6⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x49,0x8b,0x48,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .r8, disp := 16}), 4⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x0f,0x85,0xda,0x00,0x00,0x00], ⟨.jcc .ne 218, 6⟩),
   ([0x4d,0x8b,0x48,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x49,0xc7,0xc2,0x90,0x06,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 1680), 7⟩),
   ([0x4d,0x0f,0xaf,0xca], ⟨.imulr .q .r9 (.reg .r10) none, 4⟩),
   ([0x4c,0x8b,0x87,0x10,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1296}), 7⟩),
   ([0x4d,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x48,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 8}), 4⟩),
   ([0x49,0x81,0xe1,0x00,0x04,0x00,0x00], ⟨.bin .and .q (.reg .r9) (.imm 1024), 7⟩),
   ([0x4d,0x85,0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x0f,0x84,0xaa,0x00,0x00,0x00], ⟨.jcc .e 170, 6⟩),
   ([0x4d,0x8b,0x88,0x80,0x06,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1664}), 7⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x4c,0x8b,0x56,0x18], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x4d,0x39,0xd1], ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩),
   ([0x0f,0x85,0x91,0x00,0x00,0x00], ⟨.jcc .ne 145, 6⟩),
   ([0x4c,0x8b,0x44,0x24,0x38], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x0f,0x85,0xa8,0x00,0x00,0x00], ⟨.jcc .ne 168, 6⟩),
   ([0x48,0xc7,0xc1,0x04,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 4), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0x48,0x8b,0x54,0x24,0x30], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0xe8,0xf2,0x48,0xff,0xff], ⟨.call (.rel (-46862)), 5⟩),
   ([0xe9,0x97,0x00,0x00,0x00], ⟨.jmp (.rel (151)), 5⟩),
   ([0x48,0x83,0xc6,0x18], ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩),
   ([0x48,0x8d,0x54,0x24,0x58], ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩),
   ([0xe8,0x6f,0xf8,0xff,0xff], ⟨.call (.rel (-1937)), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x58], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 88}), 5⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x74,0x4b], ⟨.jcc .e 75, 2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4d,0x8b,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .r8}), 3⟩),
   ([0x49,0xc1,0xe9,0x20], ⟨.shift .shr .q (.reg .r9) (.imm8 32), 4⟩),
   ([0x49,0x83,0xf9,0x06], ⟨.bin .cmp .q (.reg .r9) (.imm 6), 4⟩),
   ([0x75,0x36], ⟨.jcc .ne 54, 2⟩),
   ([0x4c,0x8b,0x44,0x24,0x38], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x74,0x60], ⟨.jcc .e 96, 2⟩),
   ([0x4c,0x89,0x44,0x24,0x60], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r8), 5⟩),
   ([0x48,0xc7,0xc1,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩),
   ([0x48,0x89,0x4c,0x24,0x68], ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rcx), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x58], ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x40], ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩),
   ([0xe8,0x56,0x3d,0xff,0xff], ⟨.call (.rel (-49834)), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x40], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x74,0x02], ⟨.jcc .e 2, 2⟩),
   ([0xeb,0x25], ⟨.jmp (.rel (37)), 2⟩),
   ([0x4c,0x8b,0x44,0x24,0x38], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x74,0x2a], ⟨.jcc .e 42, 2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4c,0x8b,0x87,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1504}), 7⟩),
   ([0x4c,0x01,0xc7], ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x38], ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩),
   ([0xe8,0xd7,0xf6,0xff,0xff], ⟨.call (.rel (-2345)), 5⟩),
   ([0xeb,0x0f], ⟨.jmp (.rel (15)), 2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x38], ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩),
   ([0xe8,0xd6,0xf8,0xff,0xff], ⟨.call (.rel (-1834)), 5⟩),
   ([0x48,0xc7,0xc0,0x00,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 0), 7⟩),
   ([0x48,0x81,0xc4,0x98,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 10, 13, 16, 21, 26, 31, 35, 40, 44, 47, 53, 58, 63, 68, 73, 78, 81, 87, 92, 95, 99, 102, 108, 112, 119, 123, 130, 133, 136, 140, 147, 150, 156, 163, 168, 172, 175, 181, 186, 189, 195, 202, 207, 212, 217, 222, 227, 231, 236, 241, 246, 249, 251, 256, 259, 262, 266, 270, 272, 277, 280, 282, 287, 294, 299, 304, 309, 314, 319, 322, 324, 326, 331, 334, 336, 341, 348, 351, 356, 361, 363, 368, 373, 378, 385, 392]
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

@[reducible] def streamPlacement : Stream.X86_64.Placement := ⟨-128, by decide +kernel⟩

@[reducible] def qResetPlacement : QReset.X86_64.Placement := ⟨-160, by decide +kernel⟩

end Libp2p.QOpened.X86_64
