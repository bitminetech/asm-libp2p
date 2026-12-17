import X86.Semantics
import Reference.ShellClock
import Proofs.Baseline

namespace Libp2p.ShellClock.X86_64.MacOS
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40),4⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi),5⟩),
   ([0xbf,0x06,0x00,0x00,0x00], ⟨.mov .d (.reg .rdi) (.imm 6),5⟩),
   ([0xe8,0x62,0x00,0x00,0x00], ⟨.call (.rel 98),5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x74,0x53], ⟨.jcc .e 83,2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0xb9,0xe8,0x03,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 1000),5⟩),
   ([0x48,0xf7,0xf1], ⟨.muldiv .div .q (.reg .rcx),3⟩),
   ([0x48,0x89,0x47,0x28], ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax),4⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0x48,0xf7,0xf1], ⟨.muldiv .div .q (.reg .rcx),3⟩),
   ([0x48,0x89,0x07], ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax),3⟩),
   ([0xbf,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rdi) (.imm 0),5⟩),
   ([0xe8,0x38,0x00,0x00,0x00], ⟨.call (.rel 56),5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x74,0x29], ⟨.jcc .e 41,2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0xb9,0x00,0xca,0x9a,0x3b], ⟨.mov .d (.reg .rcx) (.imm 1000000000),5⟩),
   ([0x48,0xf7,0xf1], ⟨.muldiv .div .q (.reg .rcx),3⟩),
   ([0x48,0x89,0x47,0x30], ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax),4⟩),
   ([0x48,0x8d,0x7f,0x08], ⟨.lea .q .rdi {base := some .rdi, disp := 8},4⟩),
   ([0xbe,0x20,0x00,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 32),5⟩),
   ([0xe8,0x17,0x00,0x00,0x00], ⟨.call (.rel 23),5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩),
   ([0x75,0x04], ⟨.jcc .ne 4,2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0xeb,0x05], ⟨.jmp (.rel 5),2⟩),
   ([0xb8,0x08,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 8),5⟩),
   ([0x48,0x83,0xc4,0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,9,14,19,22,24,29,31,36,39,43,45,48,51,56,61,64,66,71,73,78,81,85,89,94,99,101,103,105,107,112,116]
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

end Libp2p.ShellClock.X86_64.MacOS
