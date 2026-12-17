import X86.Semantics
import Reference.ShellWsaStart
import Proofs.Baseline

namespace Libp2p.ShellWsaStart.X86_64
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x81,0xec,0xc8,0x01,0,0], ⟨.bin .sub .q (.reg .rsp) (.imm 456), 7⟩),
   ([0xb9,2,2,0,0], ⟨.mov .d (.reg .rcx) (.imm 514), 5⟩),
   ([0x48,0x8d,0x54,0x24,0x20], ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩),
   ([0xe8,0x1a,0xa5,3,0], ⟨.call (.rel 0x3a51a), 5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xb8,8,0,0,0], ⟨.mov .d (.reg .rax) (.imm 8), 5⟩),
   ([0x75,10], ⟨.jcc .ne 10, 2⟩),
   ([0x48,0xc7,0x47,0x48,1,0,0,0], ⟨.mov .q (.mem {base := some .rdi, disp := 72}) (.imm 1), 8⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x81,0xc4,0xc8,0x01,0,0], ⟨.bin .add .q (.reg .rsp) (.imm 456), 7⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,7,12,17,22,24,29,31,39,41,48]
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

end Libp2p.ShellWsaStart.X86_64
