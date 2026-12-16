import X86.Semantics
import Reference.StreamNew

namespace Libp2p.StreamNew.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x89,0xf8,0x05,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 1528}), 7⟩),
   ([0x48,0xc1,0xe9,0x08], ⟨.shift .shr .q (.reg .rcx) (.imm8 8), 4⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0x89,0xfe], ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x86,0x20,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 1312}), 7⟩),
   ([0x48,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x86,0x28,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 1320}), 7⟩),
   ([0x48,0x21,0xc8], ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x48,0x89,0x44,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x28,0x70,0x01,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 368), 9⟩),
   ([0x48,0x8d,0x7c,0x24,0x18], ⟨.lea .q .rdi {base := some .rsp, disp := 24}, 5⟩),
   ([0xe8,0x48,0x83,0xff,0xff], ⟨.call (.rel (-31928)), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x84,0xd6,0x00,0x00,0x00], ⟨.jcc .e 214, 6⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x89,0xc2], ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x49,0x89,0xc8], ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x48,0x2b,0x8f,0x10,0x05,0x00,0x00], ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rdi, disp := 1296}), 7⟩),
   ([0x49,0xb9,0xb2,0x1f,0xfb,0xb1,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.imm 7280992178), 10⟩),
   ([0x49,0x0f,0xaf,0xc9], ⟨.imulr .q .rcx (.reg .r9) none, 4⟩),
   ([0x48,0xc1,0xe9,0x05], ⟨.shift .shr .q (.reg .rcx) (.imm8 5), 4⟩),
   ([0x89,0xc9], ⟨.mov .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48,0x89,0x4a,0x08], ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .rcx), 4⟩),
   ([0x48,0x8b,0x4e,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x89,0x4a,0x10], ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .rcx), 4⟩),
   ([0x48,0x8b,0x4e,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x89,0x4a,0x18], ⟨.mov .q (.mem {base := some .rdx, disp := 24}) (.reg .rcx), 4⟩),
   ([0x49,0x8b,0x48,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .r8, disp := 16}), 4⟩),
   ([0x48,0x89,0x4a,0x38], ⟨.mov .q (.mem {base := some .rdx, disp := 56}) (.reg .rcx), 4⟩),
   ([0x48,0xc7,0x42,0x40,0x00,0x00,0x04,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 64}) (.imm 262144), 8⟩),
   ([0x48,0xc7,0x42,0x48,0x00,0x00,0x04,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 72}) (.imm 262144), 8⟩),
   ([0x48,0xc7,0x42,0x58,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rdx, disp := 88}) (.imm (-1)), 8⟩),
   ([0x48,0xc7,0x42,0x60,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rdx, disp := 96}) (.imm (-1)), 8⟩),
   ([0x48,0xc7,0x42,0x78,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rdx, disp := 120}) (.imm (-1)), 8⟩),
   ([0x49,0x8b,0x88,0xf0,0x05,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .r8, disp := 1520}), 7⟩),
   ([0x48,0x89,0x4a,0x70], ⟨.mov .q (.mem {base := some .rdx, disp := 112}) (.reg .rcx), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x18], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x29,0xf0], ⟨.bin .sub .q (.reg .rax) (.reg .rsi), 3⟩),
   ([0x48,0xba,0x4e,0x6f,0x7a,0xd3,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .rdx) (.imm 7842983758), 10⟩),
   ([0x48,0x0f,0xaf,0xc2], ⟨.imulr .q .rax (.reg .rdx) none, 4⟩),
   ([0x48,0xc1,0xe8,0x05], ⟨.shift .shr .q (.reg .rax) (.imm8 5), 4⟩),
   ([0x89,0xc0], ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x49,0x89,0x80,0xf0,0x05,0x00,0x00], ⟨.mov .q (.mem {base := some .r8, disp := 1520}) (.reg .rax), 7⟩),
   ([0x49,0x8b,0x90,0xf8,0x05,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .r8, disp := 1528}), 7⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x49,0x89,0x90,0xf8,0x05,0x00,0x00], ⟨.mov .q (.mem {base := some .r8, disp := 1528}) (.reg .rdx), 7⟩),
   ([0x48,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x74,0x19], ⟨.jcc .e 25, 2⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0xc7,0xc2,0x70,0x01,0x00,0x00], ⟨.mov .q (.reg .rdx) (.imm 368), 7⟩),
   ([0x48,0x0f,0xaf,0xca], ⟨.imulr .q .rcx (.reg .rdx) none, 4⟩),
   ([0x48,0x01,0xf1], ⟨.bin .add .q (.reg .rcx) (.reg .rsi), 3⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x89,0x41,0x78], ⟨.mov .q (.mem {base := some .rcx, disp := 120}) (.reg .rax), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 21, 24, 31, 35, 39, 42, 49, 54, 61, 64, 69, 78, 83, 88, 93, 96, 99, 105, 109, 114, 117, 120, 123, 126, 129, 136, 146, 150, 154, 156, 160, 164, 168, 172, 176, 180, 184, 192, 200, 208, 216, 224, 231, 235, 240, 243, 253, 257, 261, 263, 270, 277, 281, 288, 292, 294, 298, 305, 309, 312, 315, 319, 321, 325]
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

end Libp2p.StreamNew.X86_64
