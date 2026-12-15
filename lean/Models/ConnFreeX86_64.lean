import X86.Semantics
import Reference.ConnFree
import Models.HeapFreeX86_64Contract

namespace Libp2p.ConnFree.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
   ([0x48,0x8b,0x16], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x82,0x80,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 128}), 7⟩),
   ([0x48,0xc7,0x82,0x80,0x00,0x00,0x00,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 128}) (.imm 0), 11⟩),
   ([0xc7,0x42,0x04,0x00,0x00,0x00,0x00], ⟨.mov .d (.mem {base := some .rdx, disp := 4}) (.imm 0), 7⟩),
   ([0x48,0x8b,0x8f,0x30,0x06,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 1584}), 7⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0x89,0x8f,0x30,0x06,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 1584}) (.reg .rcx), 7⟩),
   ([0x48,0x89,0x04,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩),
   ([0x48,0x89,0xe6], ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩),
   ([0xe8,0x6f,0x98,0xff,0xff], ⟨.call (.rel (-26513)), 5⟩),
   ([0x48,0x83,0xc4,0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 10, 17, 28, 35, 42, 46, 53, 57, 60, 65, 69]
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

end Libp2p.ConnFree.X86_64
