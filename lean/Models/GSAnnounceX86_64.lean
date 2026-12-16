import X86.Semantics
import Reference.GSAnnounce

namespace Libp2p.GSAnnounce.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x78], ⟨.bin .sub .q (.reg .rsp) (.imm 120), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x4c,0x8b,0x46,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x8b,0x16], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x74,0x78], ⟨.jcc .e 120, 2⟩),
   ([0x48,0x89,0x54,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdx), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x01,0xd7], ⟨.bin .add .q (.reg .rdi) (.reg .rdx), 3⟩),
   ([0x48,0x81,0xc2,0xb8,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rdx) (.imm 184), 7⟩),
   ([0x49,0x83,0xe8,0x01], ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩),
   ([0x48,0x8b,0x4e,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x89,0x4c,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rcx), 5⟩),
   ([0x48,0x8b,0x4e,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48,0x89,0x4c,0x24,0x60], ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rcx), 5⟩),
   ([0x48,0x8b,0x4e,0x20], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x48,0x89,0x4c,0x24,0x68], ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rcx), 5⟩),
   ([0x48,0x8b,0x4e,0x28], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩),
   ([0x48,0x89,0x4c,0x24,0x70], ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rcx), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x28], ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩),
   ([0xe8,0x38,0xdd,0xff,0xff], ⟨.call (.rel (-8904)), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x28], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74,0x0e], ⟨.jcc .e 14, 2⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8d,0x74,0x24,0x28], ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩),
   ([0xe8,0x70,0xef,0xff,0xff], ⟨.call (.rel (-4240)), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x18], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0xeb,0x83], ⟨.jmp (.rel (-125)), 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x78], ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 17, 20, 23, 25, 30, 34, 37, 44, 48, 53, 58, 62, 67, 71, 76, 80, 85, 89, 94, 99, 104, 109, 112, 114, 118, 123, 128, 133, 138, 143, 145, 147, 151]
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

end Libp2p.GSAnnounce.X86_64
