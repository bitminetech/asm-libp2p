import X86.Semantics
import Reference.ConnNew

namespace Libp2p.ConnNew.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x48,0x89,0xfe], ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x86,0x10,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 1296}), 7⟩),
   ([0x48,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x86,0x18,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 1304}), 7⟩),
   ([0x48,0x89,0x44,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x28,0x90,0x06,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 1680), 9⟩),
   ([0x48,0x8d,0x7c,0x24,0x18], ⟨.lea .q .rdi {base := some .rsp, disp := 24}, 5⟩),
   ([0xe8,0xf0,0x75,0xfe,0xff], ⟨.call (.rel (-100880)), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x84,0xba,0x00,0x00,0x00], ⟨.jcc .e 186, 6⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0xf7,0x06,0x00,0x04,0x00,0x00], ⟨.bin .test .q (.mem {base := some .rsi}) (.imm 1024), 7⟩),
   ([0x75,0x54], ⟨.jcc .ne 84, 2⟩),
   ([0x48,0xc7,0x44,0x24,0x30,0x10,0x00,0x01,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 65552), 9⟩),
   ([0x48,0x8d,0x74,0x24,0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x38], ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩),
   ([0xe8,0x85,0xfe,0xff,0xff], ⟨.call (.rel (-379)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x8b,0x4c,0x24,0x38], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x75,0x14], ⟨.jcc .ne 20, 2⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩),
   ([0x89,0xc9], ⟨.mov .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48,0x89,0x08], ⟨.mov .q (.mem {base := some .rax}) (.reg .rcx), 3⟩),
   ([0x48,0xc7,0x02,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx}) (.imm 0), 7⟩),
   ([0xeb,0x61], ⟨.jmp (.rel (97)), 2⟩),
   ([0x48,0x89,0xc2], ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x89,0x8a,0x80,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 128}) (.reg .rcx), 7⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x89,0x48,0x08], ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rcx), 4⟩),
   ([0x48,0xc7,0x40,0x10,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.imm (-1)), 8⟩),
   ([0x48,0xc7,0x80,0xf0,0x05,0x00,0x00,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rax, disp := 1520}) (.imm (-1)), 11⟩),
   ([0x48,0xc7,0x80,0xb8,0x05,0x00,0x00,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rax, disp := 1464}) (.imm (-1)), 11⟩),
   ([0x48,0xc7,0x80,0x08,0x06,0x00,0x00,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rax, disp := 1544}) (.imm (-1)), 11⟩),
   ([0x48,0x8b,0x4e,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x03,0x8f,0xc0,0x02,0x00,0x00], ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rdi, disp := 704}), 7⟩),
   ([0x48,0x89,0x48,0x40], ⟨.mov .q (.mem {base := some .rax, disp := 64}) (.reg .rcx), 4⟩),
   ([0x48,0x8b,0x8f,0x30,0x06,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 1584}), 7⟩),
   ([0x48,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0x89,0x8f,0x30,0x06,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 1584}) (.reg .rcx), 7⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 21, 28, 33, 40, 45, 54, 59, 64, 69, 72, 75, 81, 85, 90, 97, 99, 108, 113, 118, 123, 127, 132, 137, 140, 145, 148, 150, 153, 156, 158, 161, 168, 170, 173, 176, 183, 186, 189, 193, 201, 212, 223, 234, 238, 245, 249, 256, 260, 267, 269, 273]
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

end Libp2p.ConnNew.X86_64
