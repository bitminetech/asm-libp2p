import X86.Semantics
import Reference.GossipOutReady

namespace Libp2p.GossipOutReady.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x78], ⟨.bin .sub .q (.reg .rsp) (.imm 120), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x8b,0x56,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x89,0x54,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdx), 5⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x4a,0x48], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx, disp := 72}), 4⟩),
   ([0x4c,0x8b,0x46,0x18], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x4c,0x09,0xc1], ⟨.bin .or .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x48,0x89,0x4a,0x48], ⟨.mov .q (.mem {base := some .rdx, disp := 72}) (.reg .rcx), 4⟩),
   ([0x48,0x8b,0x4e,0x20], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74,0x0a], ⟨.jcc .e 10, 2⟩),
   ([0x48,0x8d,0x74,0x24,0x28], ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩),
   ([0xe8,0xa5,0xab,0x00,0x00], ⟨.call (.rel (43941)), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x4c,0x8b,0x46,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x8b,0x16], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x0f,0x84,0x80,0x00,0x00,0x00], ⟨.jcc .e 128, 6⟩),
   ([0x48,0x89,0x54,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rdx), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x01,0xd7], ⟨.bin .add .q (.reg .rdi) (.reg .rdx), 3⟩),
   ([0x48,0x81,0xc2,0xc8,0x01,0x00,0x00], ⟨.bin .add .q (.reg .rdx) (.imm 456), 7⟩),
   ([0x49,0x83,0xe8,0x01], ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩),
   ([0x48,0x8b,0x4e,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x89,0x4c,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩),
   ([0xb9,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x60], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rcx), 5⟩),
   ([0x4c,0x8b,0x0f], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩),
   ([0x4c,0x8b,0x57,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x4d,0x89,0xd3], ⟨.mov .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x49,0xc1,0xeb,0x02], ⟨.shift .shr .q (.reg .r11) (.imm8 2), 4⟩),
   ([0x49,0x21,0xcb], ⟨.bin .and .q (.reg .r11) (.reg .rcx), 3⟩),
   ([0x4c,0x89,0x5c,0x24,0x68], ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r11), 5⟩),
   ([0x4d,0x89,0xd3], ⟨.mov .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x49,0xc1,0xeb,0x03], ⟨.shift .shr .q (.reg .r11) (.imm8 3), 4⟩),
   ([0x49,0x21,0xcb], ⟨.bin .and .q (.reg .r11) (.reg .rcx), 3⟩),
   ([0x4c,0x89,0x5c,0x24,0x70], ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .r11), 5⟩),
   ([0x4d,0x21,0xd1], ⟨.bin .and .q (.reg .r9) (.reg .r10), 3⟩),
   ([0x74,0x0e], ⟨.jcc .e 14, 2⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8d,0x74,0x24,0x28], ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩),
   ([0xe8,0xc4,0xf0,0xff,0xff], ⟨.call (.rel (-3900)), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x18], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0xe9,0x77,0xff,0xff,0xff], ⟨.jmp (.rel (-137)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x78], ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 17, 22, 25, 29, 33, 36, 40, 44, 47, 49, 54, 59, 64, 68, 71, 74, 80, 85, 89, 92, 99, 103, 108, 113, 117, 122, 127, 132, 135, 139, 142, 146, 149, 154, 157, 161, 164, 169, 172, 174, 178, 183, 188, 193, 198, 203, 208, 210, 214]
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

end Libp2p.GossipOutReady.X86_64
