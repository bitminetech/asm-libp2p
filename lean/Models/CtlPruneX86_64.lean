import X86.Semantics
import Reference.CtlPrune
import Models.HeapFreeX86_64Contract

namespace Libp2p.CtlPrune.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x81,0xec,0x88,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩),
   ([0x48,0x89,0x74,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩),
   ([0x48,0x03,0x3e], ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x89,0x7c,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdi), 5⟩),
   ([0x4c,0x8b,0x46,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x4c,0x89,0x44,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x38,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩),
   ([0x48,0xc7,0x44,0x24,0x40,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 18446744073709551615), 9⟩),
   ([0x4c,0x8b,0x46,0x18], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x4c,0x89,0x44,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r8), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x28], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x30], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x49,0x89,0xf9], ⟨.mov .q (.reg .r9) (.reg .rdi), 3⟩),
   ([0x48,0x83,0xe7,0xf8], ⟨.bin .and .q (.reg .rdi) (.imm 18446744073709551608), 4⟩),
   ([0x49,0x83,0xe1,0x07], ⟨.bin .and .q (.reg .r9) (.imm 7), 4⟩),
   ([0x4c,0x89,0x4c,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r9), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r8), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x50], ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩),
   ([0xe8,0xe5,0x24,0xff,0xff], ⟨.call (.rel (-56091)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x50], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩),
   ([0x48,0x83,0xf8,0x01], ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩),
   ([0x0f,0x85,0x8a,0x00,0x00,0x00], ⟨.jcc .ne (138), 6⟩),
   ([0x48,0x8b,0x7c,0x24,0x28], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x30], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x4c,0x8b,0x4c,0x24,0x78], ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 120}), 5⟩),
   ([0x4e,0x8d,0x14,0x0f], ⟨.lea .q .r10 {base := some .rdi, index := some .r9}, 4⟩),
   ([0x4c,0x89,0x54,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r10), 5⟩),
   ([0x4d,0x29,0xc8], ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x4c,0x89,0x44,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x58], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 88}), 5⟩),
   ([0x4c,0x8b,0x4c,0x24,0x60], ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 96}), 5⟩),
   ([0x4c,0x8b,0x54,0x24,0x68], ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 104}), 5⟩),
   ([0x49,0x83,0xf8,0x01], ⟨.bin .cmp .q (.reg .r8) (.imm 1), 4⟩),
   ([0x75,0x1d], ⟨.jcc .ne (29), 2⟩),
   ([0x49,0x83,0xf9,0x02], ⟨.bin .cmp .q (.reg .r9) (.imm 2), 4⟩),
   ([0x75,0x8d], ⟨.jcc .ne (-115), 2⟩),
   ([0x49,0x01,0xfa], ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩),
   ([0x4c,0x89,0x54,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .r10), 5⟩),
   ([0x4c,0x8b,0x54,0x24,0x70], ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 112}), 5⟩),
   ([0x4c,0x89,0x54,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r10), 5⟩),
   ([0xe9,0x76,0xff,0xff,0xff], ⟨.jmp (.rel (-138)), 5⟩),
   ([0x49,0x83,0xf8,0x03], ⟨.bin .cmp .q (.reg .r8) (.imm 3), 4⟩),
   ([0x0f,0x85,0x6c,0xff,0xff,0xff], ⟨.jcc .ne (-148), 6⟩),
   ([0x4d,0x85,0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x0f,0x85,0x63,0xff,0xff,0xff], ⟨.jcc .ne (-157), 6⟩),
   ([0x49,0x81,0xfa,0x80,0x51,0x01,0x00], ⟨.bin .cmp .q (.reg .r10) (.imm 86400), 7⟩),
   ([0x72,0x07], ⟨.jcc .b (7), 2⟩),
   ([0x49,0xc7,0xc2,0x80,0x51,0x01,0x00], ⟨.mov .q (.reg .r10) (.imm 86400), 7⟩),
   ([0x49,0xc7,0xc1,0xe8,0x03,0x00,0x00], ⟨.mov .q (.reg .r9) (.imm 1000), 7⟩),
   ([0x4d,0x0f,0xaf,0xd1], ⟨.imulr .q .r10 (.reg .r9) none, 4⟩),
   ([0x4c,0x89,0x54,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r10), 5⟩),
   ([0xe9,0x3e,0xff,0xff,0xff], ⟨.jmp (.rel (-194)), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x40], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x49,0x81,0xf8,0x01,0x01,0x00,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 257), 7⟩),
   ([0x0f,0x83,0xa3,0x00,0x00,0x00], ⟨.jcc .ae (163), 6⟩),
   ([0x4c,0x8b,0x4c,0x24,0x38], ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x4c,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x4d,0x8b,0x52,0x10], ⟨.mov .q (.reg .r10) (.mem {base := some .r10, disp := 16}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x18], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4d,0x85,0xd2], ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩),
   ([0x0f,0x84,0x82,0x00,0x00,0x00], ⟨.jcc .e (130), 6⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x29], ⟨.jcc .e (41), 2⟩),
   ([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x4c,0x39,0xc0], ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x75,0x20], ⟨.jcc .ne (32), 2⟩),
   ([0x48,0x8d,0x56,0x20], ⟨.lea .q .rdx {base := some .rsi, disp := 32}, 4⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x4c,0x39,0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x74,0x26], ⟨.jcc .e (38), 2⟩),
   ([0x41,0x0f,0xb6,0x04,0x09], ⟨.movx .zero .d .b .rax (.mem {base := some .r9, index := some .rcx}), 5⟩),
   ([0x44,0x0f,0xb6,0x1c,0x0a], ⟨.movx .zero .d .b .r11 (.mem {base := some .rdx, index := some .rcx}), 5⟩),
   ([0x4c,0x39,0xd8], ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x75,0x06], ⟨.jcc .ne (6), 2⟩),
   ([0x48,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩),
   ([0xeb,0xe6], ⟨.jmp (.rel (-26)), 2⟩),
   ([0x48,0x83,0xc7,0x40], ⟨.bin .add .q (.reg .rdi) (.imm 64), 4⟩),
   ([0x48,0x81,0xc6,0xc8,0x01,0x00,0x00], ⟨.bin .add .q (.reg .rsi) (.imm 456), 7⟩),
   ([0x49,0x83,0xea,0x01], ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩),
   ([0xeb,0xb5], ⟨.jmp (.rel (-75)), 2⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x8b,0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩),
   ([0x48,0x83,0xe0,0x02], ⟨.bin .and .q (.reg .rax) (.imm 2), 4⟩),
   ([0x74,0x12], ⟨.jcc .e (18), 2⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x83,0xc2,0x20], ⟨.bin .add .q (.reg .rdx) (.imm 32), 4⟩),
   ([0x48,0x8d,0x4a,0x08], ⟨.lea .q .rcx {base := some .rdx, disp := 8}, 4⟩),
   ([0xe8,0x47,0xd4,0xfe,0xff], ⟨.call (.rel (-76729)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x10], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x76,0x20], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x48,0x03,0x74,0x24,0x48], ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x48,0x8b,0x57,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x48,0x39,0xf2], ⟨.bin .cmp .q (.reg .rdx) (.reg .rsi), 3⟩),
   ([0x73,0x04], ⟨.jcc .ae (4), 2⟩),
   ([0x48,0x89,0x77,0x10], ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rsi), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x81,0xc4,0x88,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 12, 17, 22, 25, 30, 34, 39, 48, 57, 61, 66, 71, 76, 79, 83, 87, 92, 97, 102, 107, 112, 116, 122, 127, 132, 137, 141, 146, 149, 154, 159, 164, 169, 173, 175, 179, 181, 184, 189, 194, 199, 204, 208, 214, 217, 223, 230, 232, 239, 246, 250, 255, 260, 265, 272, 278, 283, 288, 292, 297, 302, 305, 311, 314, 317, 319, 323, 326, 328, 332, 334, 337, 339, 344, 349, 352, 354, 358, 360, 364, 371, 375, 377, 382, 385, 389, 391, 396, 400, 404, 409, 414, 419, 423, 428, 432, 435, 437, 441, 443, 450]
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

end Libp2p.CtlPrune.X86_64
