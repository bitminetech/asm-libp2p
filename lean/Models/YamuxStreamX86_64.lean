import X86.Semantics
import Reference.YamuxStream

namespace Libp2p.YamuxStream.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x89,0x4c,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx), 5⟩),
   ([0x48,0x8b,0x81,0xf0,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 1520}), 7⟩),
   ([0x48,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x46,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x89,0x44,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x18], ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩),
   ([0xe8,0xeb,0xfb,0xff,0xff], ⟨.call (.rel (-1045)), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x8b,0x4c,0x24,0x28], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74,0x25], ⟨.jcc .e 37, 2⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x85,0xbc,0x00,0x00,0x00], ⟨.jcc .ne 188, 6⟩),
   ([0x48,0xc7,0x44,0x24,0x28,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8d,0x74,0x24,0x18], ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩),
   ([0xe8,0xb9,0xfb,0xff,0xff], ⟨.call (.rel (-1095)), 5⟩),
   ([0xe9,0xa0,0x00,0x00,0x00], ⟨.jmp (.rel (160)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x85,0x90,0x00,0x00,0x00], ⟨.jcc .ne 144, 6⟩),
   ([0x48,0x8b,0x4c,0x24,0x30], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48,0x8b,0x41,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}), 4⟩),
   ([0x48,0x33,0x44,0x24,0x20], ⟨.bin .xor .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0xa9,0x01,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩),
   ([0x74,0x7a], ⟨.jcc .e 122, 2⟩),
   ([0x48,0x8b,0x81,0x00,0x06,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 1536}), 7⟩),
   ([0x48,0x3d,0x00,0x01,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 256), 6⟩),
   ([0x73,0x53], ⟨.jcc .ae 83, 2⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48,0x89,0x44,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x18], ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩),
   ([0xe8,0x22,0xdf,0xff,0xff], ⟨.call (.rel (-8414)), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x22], ⟨.jcc .e 34, 2⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0xc7,0x40,0x18,0x04,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.imm 4), 8⟩),
   ([0x48,0x8b,0x4c,0x24,0x30], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x38], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x48,0x89,0x81,0x00,0x06,0x00,0x00], ⟨.mov .q (.mem {base := some .rcx, disp := 1536}) (.reg .rax), 7⟩),
   ([0xeb,0x1f], ⟨.jmp (.rel (31)), 2⟩),
   ([0x48,0x8b,0x7c,0x24,0x30], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48,0x81,0xc7,0x60,0x06,0x00,0x00], ⟨.bin .add .q (.reg .rdi) (.imm 1632), 7⟩),
   ([0x48,0x8d,0x74,0x24,0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0xe8,0x6d,0xfb,0xff,0xff], ⟨.call (.rel (-1171)), 5⟩),
   ([0xeb,0x07], ⟨.jmp (.rel (7)), 2⟩),
   ([0x48,0xc7,0x02,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rdx}) (.imm (-1)), 7⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 21, 24, 29, 36, 41, 45, 50, 54, 59, 64, 69, 74, 77, 82, 85, 87, 90, 96, 105, 109, 114, 119, 124, 127, 133, 138, 142, 147, 153, 155, 162, 168, 170, 174, 179, 183, 188, 191, 196, 201, 206, 211, 214, 217, 219, 223, 226, 234, 239, 244, 251, 253, 258, 265, 270, 275, 277, 284, 286, 290]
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

end Libp2p.YamuxStream.X86_64
