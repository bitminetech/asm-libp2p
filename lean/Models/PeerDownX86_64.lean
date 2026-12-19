import X86.Semantics
import Reference.PeerDown
import Models.HeapFreeX86_64Contract

namespace Libp2p.PeerDown.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x58], ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩),
   ([0x48,0x89,0x7c,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩),
   ([0x48,0x8b,0x46,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 40}), 4⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0x89,0x44,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩),
   ([0xe8,0x5c,0x6f,0xff,0xff], ⟨.call (.rel (-37028)), 5⟩),
   ([0x48,0xc7,0x04,0x24,0x50,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp}) (.imm 80), 8⟩),
   ([0x48,0xc7,0x44,0x24,0x08,0x08,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 8), 9⟩),
   ([0x48,0x8b,0x7c,0x24,0x40], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x48,0x89,0xe6], ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩),
   ([0xe8,0x2e,0x95,0xfe,0xff], ⟨.call (.rel (-92882)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75,0x6e], ⟨.jcc .ne 110, 2⟩),
   ([0x48,0x8b,0x54,0x24,0x40], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x48], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x48,0x03,0x52,0x10], ⟨.bin .add .q (.reg .rdx) (.mem {base := some .rdx, disp := 16}), 4⟩),
   ([0x48,0x83,0xea,0x38], ⟨.bin .sub .q (.reg .rdx) (.imm 56), 4⟩),
   ([0x48,0x8b,0x4c,0x24,0x38], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0xc1,0xe0,0x20], ⟨.shift .shl .q (.reg .rax) (.imm8 32), 4⟩),
   ([0x48,0x03,0x01], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx}), 3⟩),
   ([0x48,0x89,0x42,0x10], ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x89,0x42,0x18], ⟨.mov .q (.mem {base := some .rdx, disp := 24}) (.reg .rax), 4⟩),
   ([0x48,0xc7,0x04,0x24,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩),
   ([0x48,0xc7,0x44,0x24,0x08,0x30,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 48), 9⟩),
   ([0x48,0xc7,0x44,0x24,0x10,0x30,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 48), 9⟩),
   ([0x48,0xc7,0x44,0x24,0x18,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 9⟩),
   ([0x48,0xc7,0x44,0x24,0x20,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩),
   ([0x48,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩),
   ([0x48,0x89,0xe7], ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩),
   ([0x48,0x83,0xc6,0x18], ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩),
   ([0x48,0x83,0xc2,0x20], ⟨.bin .add .q (.reg .rdx) (.imm 32), 4⟩),
   ([0xe8,0x3b,0x8e,0xfe,0xff], ⟨.call (.rel (-94661)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x30], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x38], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x48], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x48,0xc7,0x42,0x08,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.imm 18446744073709551615), 8⟩),
   ([0x48,0xc7,0x42,0x50,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rdx, disp := 80}) (.imm 18446744073709551615), 8⟩),
   ([0x48,0xc7,0x42,0x58,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rdx, disp := 88}) (.imm 18446744073709551615), 8⟩),
   ([0x48,0x8b,0x87,0x98,0x03,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 920}), 7⟩),
   ([0x48,0x8b,0x8f,0xd8,0x03,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 984}), 7⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x32], ⟨.jcc .e 50, 2⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74,0x2d], ⟨.jcc .e 45, 2⟩),
   ([0x48,0x03,0x4e,0x08], ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x89,0x8a,0x98,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 152}) (.reg .rcx), 7⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48,0xc1,0xe0,0x20], ⟨.shift .shl .q (.reg .rax) (.imm8 32), 4⟩),
   ([0x48,0xc1,0xe8,0x20], ⟨.shift .shr .q (.reg .rax) (.imm8 32), 4⟩),
   ([0x48,0xc7,0xc1,0x02,0x00,0x00,0x00], ⟨.mov .q (.reg .rcx) (.imm 2), 7⟩),
   ([0x48,0xc1,0xe1,0x20], ⟨.shift .shl .q (.reg .rcx) (.imm8 32), 4⟩),
   ([0x48,0x01,0xc8], ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x48,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0xeb,0x1b], ⟨.jmp (.rel 27), 2⟩),
   ([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0xc1,0xe0,0x03], ⟨.shift .shl .q (.reg .rax) (.imm8 3), 4⟩),
   ([0x48,0x89,0x04,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x76,0x18], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48,0x01,0xfe], ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩),
   ([0x48,0x89,0xe7], ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩),
   ([0xe8,0xe4,0x0f,0xff,0xff], ⟨.call (.rel (-61468)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x58], ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 9, 14, 19, 23, 26, 31, 36, 44, 53, 58, 61, 66, 69, 71, 76, 81, 85, 89, 94, 97, 101, 104, 108, 112, 116, 124, 133, 142, 151, 160, 165, 168, 172, 176, 181, 186, 191, 196, 204, 212, 220, 227, 234, 237, 239, 242, 244, 248, 255, 258, 262, 266, 270, 277, 281, 284, 287, 289, 293, 297, 301, 305, 308, 311, 316, 318, 322]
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

end Libp2p.PeerDown.X86_64
