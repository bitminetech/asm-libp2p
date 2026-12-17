import X86.Semantics
import Reference.ShellPollWindows
import Proofs.Baseline

namespace Libp2p.ShellPollWindows.X86_64
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56),4⟩),
   ([0x48,0x89,0x4c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx),5⟩),
   ([0x48,0x89,0xf9], ⟨.mov .q (.reg .rcx) (.reg .rdi),3⟩),
   ([0x4c,0x8b,2], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx}),3⟩),
   ([0x4c,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp,disp := 40}) (.reg .r8),5⟩),
   ([0x48,0x8b,0x16], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}),3⟩),
   ([0xe8,0x54,0xa3,3,0], ⟨.call (.rel 0x3a354),5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩),
   ([0x79,12], ⟨.jcc .ns 12,2⟩),
   ([0x48,0x8b,0x4c,0x24,0x28], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp,disp := 40}),5⟩),
   ([0xe8,6,0xa6,3,0], ⟨.call (.rel 0x3a606),5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x89,0xc0], ⟨.mov .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x8b,0x4c,0x24,0x20], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp,disp := 32}),5⟩),
   ([0x48,0x89,1], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax),3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x83,0xc4,0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,9,12,15,20,23,28,30,32,37,42,44,46,51,54,56,60]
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

end Libp2p.ShellPollWindows.X86_64
