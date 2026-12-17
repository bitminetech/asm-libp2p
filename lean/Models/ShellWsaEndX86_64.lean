import X86.Semantics
import Reference.ShellWsaEnd
import Proofs.Baseline

namespace Libp2p.ShellWsaEnd.X86_64
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩),
   ([0x48,0x83,0x7f,0x48,0], ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 72}) (.imm 0), 5⟩),
   ([0x74,0x16], ⟨.jcc .e 22, 2⟩),
   ([0xe8,0xa0,0xa4,3,0], ⟨.call (.rel 0x3a4a0), 5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xb8,8,0,0,0], ⟨.mov .d (.reg .rax) (.imm 8), 5⟩),
   ([0x75,10], ⟨.jcc .ne 10, 2⟩),
   ([0x48,0xc7,0x47,0x48,0,0,0,0], ⟨.mov .q (.mem {base := some .rdi, disp := 72}) (.imm 0), 8⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,9,11,16,18,23,25,33,35,39]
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

end Libp2p.ShellWsaEnd.X86_64
