import X86.Semantics
import Reference.McDropTail

namespace Libp2p.McDropTail.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x48,0x8b,0x87,0x10,0x06,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1552}), 7⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x51], ⟨.jcc .e 81, 2⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0xe8,0x61,0x39,0xff,0xff], ⟨.call (.rel (-50847)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x8b,0x56,0x20], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x48,0xc7,0x44,0x17,0x48,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, index := some .rdx, disp := 72}) (.imm 0), 9⟩),
   ([0x48,0x8b,0x87,0x10,0x06,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1552}), 7⟩),
   ([0x48,0xff,0xc8], ⟨.un .dec .q (.reg .rax), 3⟩),
   ([0x48,0x89,0x87,0x10,0x06,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 1552}) (.reg .rax), 7⟩),
   ([0x48,0x8b,0x97,0x70,0x05,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 1392}), 7⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x03,0xbf,0x80,0x05,0x00,0x00], ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rdi, disp := 1408}), 7⟩),
   ([0x48,0x83,0xc6,0x08], ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩),
   ([0xe8,0xcf,0xf8,0xff,0xff], ⟨.call (.rel (-1841)), 5⟩),
   ([0x48,0x83,0xc4,0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 11, 14, 16, 21, 26, 31, 36, 41, 45, 54, 61, 64, 71, 78, 81, 88, 92, 97, 101]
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

end Libp2p.McDropTail.X86_64
