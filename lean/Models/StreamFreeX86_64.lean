import X86.Semantics
import Reference.StreamFree

namespace Libp2p.StreamFree.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x18], ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0xe8,0x3e,0xdf,0xfe,0xff], ⟨.call (.rel (-73922)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x83,0xc6,0x08], ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩),
   ([0xe8,0xfc,0x50,0xfe,0xff], ⟨.call (.rel (-110340)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x83,0xc6,0x10], ⟨.bin .add .q (.reg .rsi) (.imm 16), 4⟩),
   ([0xe8,0xea,0x50,0xfe,0xff], ⟨.call (.rel (-110358)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x16], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x4e,0x40], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 64}), 4⟩),
   ([0x48,0x89,0x4a,0x18], ⟨.mov .q (.mem {base := some .rdx, disp := 24}) (.reg .rcx), 4⟩),
   ([0x48,0x8b,0x4e,0x48], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 72}), 4⟩),
   ([0x48,0x89,0x4a,0x60], ⟨.mov .q (.mem {base := some .rdx, disp := 96}) (.reg .rcx), 4⟩),
   ([0x48,0x8b,0x4e,0x50], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 80}), 4⟩),
   ([0x48,0x89,0x4a,0x68], ⟨.mov .q (.mem {base := some .rdx, disp := 104}) (.reg .rcx), 4⟩),
   ([0x48,0x8b,0x4e,0x58], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 88}), 4⟩),
   ([0x48,0x89,0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩),
   ([0x48,0x8b,0x56,0x28], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 40}), 4⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x4e,0x60], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 96}), 4⟩),
   ([0x48,0x89,0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩),
   ([0x48,0x8b,0x56,0x30], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 48}), 4⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x74,0x0a], ⟨.jcc .e (10), 2⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x4e,0x68], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 104}), 4⟩),
   ([0x48,0x89,0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩),
   ([0x48,0x8b,0x56,0x20], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x4e,0x70], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 112}), 4⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0x89,0x8a,0xf8,0x05,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 1528}) (.reg .rcx), 7⟩),
   ([0x4c,0x8b,0x46,0x18], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x49,0xc7,0xc1,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r9) (.imm (-1)), 7⟩),
   ([0x48,0x8b,0x4e,0x78], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 120}), 4⟩),
   ([0x4c,0x39,0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x49,0x0f,0x44,0xc9], ⟨.cmov .e .q .rcx (.reg .r9), 4⟩),
   ([0x48,0x89,0x8a,0x08,0x06,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 1544}) (.reg .rcx), 7⟩),
   ([0x48,0x8b,0x8e,0x80,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 128}), 7⟩),
   ([0x4c,0x39,0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x49,0x0f,0x44,0xc9], ⟨.cmov .e .q .rcx (.reg .r9), 4⟩),
   ([0x48,0x89,0x8a,0xb8,0x05,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 1464}) (.reg .rcx), 7⟩),
   ([0x48,0x8b,0x56,0x38], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 56}), 4⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x74,0x3d], ⟨.jcc .e (61), 2⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x8e,0x88,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 136}), 7⟩),
   ([0x48,0x8b,0x86,0x98,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 152}), 7⟩),
   ([0x49,0x89,0xc2], ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩),
   ([0x49,0x83,0xe2,0xf1], ⟨.bin .and .q (.reg .r10) (.imm (-15)), 4⟩),
   ([0x4c,0x39,0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x49,0x0f,0x44,0xc9], ⟨.cmov .e .q .rcx (.reg .r9), 4⟩),
   ([0x49,0x0f,0x44,0xc2], ⟨.cmov .e .q .rax (.reg .r10), 4⟩),
   ([0x48,0x89,0x4a,0x50], ⟨.mov .q (.mem {base := some .rdx, disp := 80}) (.reg .rcx), 4⟩),
   ([0x48,0x89,0x42,0x48], ⟨.mov .q (.mem {base := some .rdx, disp := 72}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x8e,0x90,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 144}), 7⟩),
   ([0x4c,0x39,0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x49,0x0f,0x44,0xc9], ⟨.cmov .e .q .rcx (.reg .r9), 4⟩),
   ([0x48,0x89,0x4a,0x58], ⟨.mov .q (.mem {base := some .rdx, disp := 88}) (.reg .rcx), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x18], ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 22, 27, 31, 36, 40, 45, 49, 54, 58, 63, 66, 69, 73, 77, 81, 85, 89, 93, 97, 100, 104, 107, 111, 114, 118, 121, 123, 126, 130, 133, 137, 140, 144, 148, 155, 159, 166, 170, 173, 177, 184, 191, 194, 198, 205, 209, 212, 214, 217, 224, 231, 234, 238, 241, 245, 249, 253, 257, 264, 267, 271, 275, 277, 281]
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

end Libp2p.StreamFree.X86_64
