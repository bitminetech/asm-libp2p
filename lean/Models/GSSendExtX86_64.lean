import X86.Semantics
import Reference.GSSendExt
import Models.HeapFreeX86_64Contract

namespace Libp2p.GSSendExt.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x18], ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x8b,0x97,0xc0,0x04,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 1216}), 7⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x74,0x48], ⟨.jcc .e (72), 2⟩),
   ([0xba,0x04,0x00,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 4), 5⟩),
   ([0x48,0x89,0x56,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rdx), 4⟩),
   ([0xba,0x03,0x00,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 3), 5⟩),
   ([0x48,0x89,0x56,0x18], ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rdx), 4⟩),
   ([0xe8,0x00,0x23,0x00,0x00], ⟨.call (.rel (8960)), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x56,0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x74,0x23], ⟨.jcc .e (35), 2⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0xc6,0x02,0x32], ⟨.mov .b (.mem {base := some .rdx}) (.imm 50), 3⟩),
   ([0xc6,0x42,0x01,0x02], ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.imm 2), 4⟩),
   ([0xc6,0x42,0x02,0x50], ⟨.mov .b (.mem {base := some .rdx, disp := 2}) (.imm 80), 4⟩),
   ([0xc6,0x42,0x03,0x01], ⟨.mov .b (.mem {base := some .rdx, disp := 3}) (.imm 1), 4⟩),
   ([0x48,0x8b,0x4e,0x28], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩),
   ([0x48,0x89,0x4e,0x08], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rcx), 4⟩),
   ([0xe8,0xcf,0x43,0xff,0xff], ⟨.call (.rel (-48177)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x18], ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 20, 23, 25, 30, 34, 39, 43, 48, 53, 57, 60, 62, 66, 69, 72, 76, 80, 84, 88, 92, 97, 99, 103]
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

end Libp2p.GSSendExt.X86_64
