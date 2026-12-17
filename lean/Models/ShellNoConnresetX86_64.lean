import X86.Semantics
import Reference.ShellNoConnreset
import Proofs.Baseline

namespace Libp2p.ShellNoConnreset.X86_64
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x58], ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩),
   ([0x48,0x8b,0x0f], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}),3⟩),
   ([0xba,12,0,0,0x98], ⟨.mov .d (.reg .rdx) (.imm 0x9800000c),5⟩),
   ([0x4c,0x8d,0x44,0x24,0x48], ⟨.lea .q .r8 {base := some .rsp, disp := 72},5⟩),
   ([0x41,0xb9,4,0,0,0], ⟨.mov .d (.reg .r9) (.imm 4),6⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x89,0x44,0x24,32], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax),5⟩),
   ([0x48,0x89,0x44,0x24,40], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax),5⟩),
   ([0x48,0x89,0x44,0x24,56], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax),5⟩),
   ([0x48,0x89,0x44,0x24,64], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax),5⟩),
   ([0x48,0x89,0x44,0x24,72], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax),5⟩),
   ([0x48,0x8d,0x44,0x24,76], ⟨.lea .q .rax {base := some .rsp, disp := 76},5⟩),
   ([0x48,0x89,0x44,0x24,48], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax),5⟩),
   ([0xe8,0xdf,0xa2,3,0], ⟨.call (.rel 0x3a2df),5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xb8,8,0,0,0], ⟨.mov .d (.reg .rax) (.imm 8), 5⟩),
   ([0x75,2], ⟨.jcc .ne 2,2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x58], ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,7,12,17,23,25,30,35,40,45,50,55,60,65,67,72,74,76,80]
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

end Libp2p.ShellNoConnreset.X86_64
