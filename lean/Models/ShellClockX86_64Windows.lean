import X86.Semantics
import Reference.ShellClock
import Proofs.Baseline

namespace Libp2p.ShellClock.X86_64.Windows
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40),4⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi),5⟩),
   ([0x48,0x8d,0x4f,0x08], ⟨.lea .q .rcx {base := some .rdi, disp := 8},4⟩),
   ([0xe8,0x7e,0x8c,0x03,0x00], ⟨.call (.rel 232574),5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩),
   ([0x0f,0x84,0x84,0x00,0x00,0x00], ⟨.jcc .e 132,6⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0x48,0x8d,0x4f,0x10], ⟨.lea .q .rcx {base := some .rdi, disp := 16},4⟩),
   ([0xe8,0x78,0x8c,0x03,0x00], ⟨.call (.rel 232568),5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩),
   ([0x74,0x72], ⟨.jcc .e 114,2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0x48,0x8b,0x47,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}),4⟩),
   ([0xb9,0x40,0x42,0x0f,0x00], ⟨.mov .d (.reg .rcx) (.imm 1000000),5⟩),
   ([0x48,0xf7,0xe1], ⟨.muldiv .mul .q (.reg .rcx),3⟩),
   ([0x48,0xf7,0x77,0x10], ⟨.muldiv .div .q (.mem {base := some .rdi, disp := 16}),4⟩),
   ([0x48,0x89,0x47,0x28], ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax),4⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0xb9,0xe8,0x03,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 1000),5⟩),
   ([0x48,0xf7,0xf1], ⟨.muldiv .div .q (.reg .rcx),3⟩),
   ([0x48,0x89,0x07], ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax),3⟩),
   ([0x48,0x8d,0x4f,0x08], ⟨.lea .q .rcx {base := some .rdi, disp := 8},4⟩),
   ([0xe8,0x25,0x8c,0x03,0x00], ⟨.call (.rel 232485),5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0x48,0x8b,0x47,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}),4⟩),
   ([0x48,0xb9,0x00,0x80,0x3e,0xd5,0xde,0xb1,0x9d,0x01], ⟨.mov .q (.reg .rcx) (.imm 116444736000000000),10⟩),
   ([0x48,0x29,0xc8], ⟨.bin .sub .q (.reg .rax) (.reg .rcx),3⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0xb9,0x80,0x96,0x98,0x00], ⟨.mov .d (.reg .rcx) (.imm 10000000),5⟩),
   ([0x48,0xf7,0xf1], ⟨.muldiv .div .q (.reg .rcx),3⟩),
   ([0x48,0x89,0x47,0x30], ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax),4⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx),2⟩),
   ([0x48,0x8d,0x57,0x08], ⟨.lea .q .rdx {base := some .rdi, disp := 8},4⟩),
   ([0x41,0xb8,0x20,0x00,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 32),6⟩),
   ([0x41,0xb9,0x02,0x00,0x00,0x00], ⟨.mov .d (.reg .r9) (.imm 2),6⟩),
   ([0xe8,0x5a,0x8a,0x03,0x00], ⟨.call (.rel 232026),5⟩),
   ([0x85,0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩),
   ([0x75,0x04], ⟨.jcc .ne 4,2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0xeb,0x05], ⟨.jmp (.rel 5),2⟩),
   ([0xb8,0x08,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 8),5⟩),
   ([0x48,0x83,0xc4,0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,9,13,18,20,26,31,35,40,42,44,49,53,58,61,65,69,71,76,79,82,86,91,96,100,110,113,115,120,123,127,129,133,139,145,150,152,154,156,158,163,167]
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

end Libp2p.ShellClock.X86_64.Windows
