import X86.Semantics
import Reference.OnUnsubscribe
import Models.HeapFreeX86_64Contract

namespace Libp2p.OnUnsubscribe.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x81,0xec,0x88,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩),
   ([0x48,0x89,0x74,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x70], ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rdx), 5⟩),
   ([0x4c,0x8b,0x47,0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x4c,0x8d,0x4f,0x18], ⟨.lea .q .r9 {base := some .rdi, disp := 24}, 4⟩),
   ([0x4c,0x8b,0x96,0x48,0x05,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 1352}), 7⟩),
   ([0x48,0x03,0xb6,0x40,0x05,0x00,0x00], ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rsi, disp := 1344}), 7⟩),
   ([0x31,0xff], ⟨.bin .xor .d (.reg .rdi) (.reg .rdi), 2⟩),
   ([0x4d,0x85,0xd2], ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩),
   ([0x0f,0x84,0x80,0x01,0x00,0x00], ⟨.jcc .e (384), 6⟩),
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
   ([0x48,0x83,0xc7,0x01], ⟨.bin .add .q (.reg .rdi) (.imm 1), 4⟩),
   ([0x48,0x81,0xc6,0xc8,0x01,0x00,0x00], ⟨.bin .add .q (.reg .rsi) (.imm 456), 7⟩),
   ([0x49,0x83,0xea,0x01], ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩),
   ([0xeb,0xb5], ⟨.jmp (.rel (-75)), 2⟩),
   ([0x48,0x8b,0x46,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0xa9,0x01,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩),
   ([0x0f,0x84,0x2e,0x01,0x00,0x00], ⟨.jcc .e (302), 6⟩),
   ([0x48,0x83,0xe0,0xf2], ⟨.bin .and .q (.reg .rax) (.imm 18446744073709551602), 4⟩),
   ([0x48,0x89,0x46,0x08], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rax), 4⟩),
   ([0x48,0x89,0x74,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x7c,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rdi), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x4c,0x29,0xc6], ⟨.bin .sub .q (.reg .rsi) (.reg .r8), 3⟩),
   ([0x48,0x89,0x74,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩),
   ([0x4d,0x8b,0x88,0x30,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1328}), 7⟩),
   ([0x4c,0x89,0x4c,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .r9), 5⟩),
   ([0x4d,0x8b,0x88,0x38,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1336}), 7⟩),
   ([0x4c,0x89,0x4c,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩),
   ([0x4d,0x8b,0x90,0x48,0x05,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 1352}), 7⟩),
   ([0x49,0xc1,0xe2,0x06], ⟨.shift .shl .q (.reg .r10) (.imm8 6), 4⟩),
   ([0x4c,0x89,0x54,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r10), 5⟩),
   ([0x4d,0x8b,0x90,0x50,0x05,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 1360}), 7⟩),
   ([0x4d,0x01,0xc2], ⟨.bin .add .q (.reg .r10) (.reg .r8), 3⟩),
   ([0x48,0xc1,0xe7,0x06], ⟨.shift .shl .q (.reg .rdi) (.imm8 6), 4⟩),
   ([0x4c,0x01,0xd7], ⟨.bin .add .q (.reg .rdi) (.reg .r10), 3⟩),
   ([0x48,0x8b,0x54,0x24,0x70], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 112}), 5⟩),
   ([0x4c,0x8b,0x12], ⟨.mov .q (.reg .r10) (.mem {base := some .rdx}), 3⟩),
   ([0x4c,0x89,0x54,0x24,0x60], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r10), 5⟩),
   ([0x4d,0x8b,0x90,0x48,0x03,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 840}), 7⟩),
   ([0x4c,0x89,0x54,0x24,0x68], ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r10), 5⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x4d,0x85,0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x74,0x65], ⟨.jcc .e (101), 2⟩),
   ([0x4c,0x8b,0x17], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi}), 3⟩),
   ([0x49,0x83,0xe2,0x02], ⟨.bin .and .q (.reg .r10) (.imm 2), 4⟩),
   ([0x74,0x4d], ⟨.jcc .e (77), 2⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x4c,0x89,0x4c,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r9), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x10], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x50], ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩),
   ([0xe8,0x5d,0x80,0xff,0xff], ⟨.call (.rel (-32675)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x18], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x8d,0x54,0x24,0x60], ⟨.lea .q .rdx {base := some .rsp, disp := 96}, 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x81,0xc1,0x98,0x03,0x00,0x00], ⟨.bin .add .q (.reg .rcx) (.imm 920), 7⟩),
   ([0xe8,0x2d,0x8d,0xff,0xff], ⟨.call (.rel (-29395)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4c,0x8b,0x4c,0x24,0x30], ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x50], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 80}), 5⟩),
   ([0x48,0x03,0x7c,0x24,0x28], ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x49,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .r9) (.imm 1), 4⟩),
   ([0x48,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩),
   ([0xeb,0x96], ⟨.jmp (.rel (-106)), 2⟩),
   ([0x48,0xc7,0x44,0x24,0x50,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 0), 9⟩),
   ([0x48,0xc7,0x44,0x24,0x58,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 0), 9⟩),
   ([0x48,0xc7,0x44,0x24,0x60,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 0), 9⟩),
   ([0x48,0x8b,0x7c,0x24,0x10], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x38], ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩),
   ([0xe8,0xf5,0x6c,0xff,0xff], ⟨.call (.rel (-37643)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x18], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x8b,0x77,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48,0x0b,0xb7,0x38,0x01,0x00,0x00], ⟨.bin .or .q (.reg .rsi) (.mem {base := some .rdi, disp := 312}), 7⟩),
   ([0x48,0x0b,0xb7,0x20,0x01,0x00,0x00], ⟨.bin .or .q (.reg .rsi) (.mem {base := some .rdi, disp := 288}), 7⟩),
   ([0x48,0x0b,0xb7,0x28,0x01,0x00,0x00], ⟨.bin .or .q (.reg .rsi) (.mem {base := some .rdi, disp := 296}), 7⟩),
   ([0x75,0x07], ⟨.jcc .ne (7), 2⟩),
   ([0x48,0xc7,0x07,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi}) (.imm 0), 7⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x81,0xc4,0x88,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 12, 17, 21, 25, 32, 39, 41, 44, 50, 53, 56, 58, 62, 65, 67, 71, 73, 76, 78, 83, 88, 91, 93, 97, 99, 103, 110, 114, 116, 120, 126, 132, 136, 140, 145, 150, 155, 158, 163, 170, 175, 182, 187, 194, 198, 203, 210, 213, 217, 220, 225, 228, 233, 240, 245, 247, 250, 252, 255, 259, 261, 266, 271, 276, 281, 286, 291, 296, 301, 306, 311, 318, 323, 328, 333, 338, 343, 347, 351, 353, 362, 371, 380, 385, 390, 395, 400, 404, 411, 418, 425, 427, 434, 436, 443]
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

end Libp2p.OnUnsubscribe.X86_64
