import X86.Semantics
import Reference.ShellClock
import Proofs.Baseline

namespace Libp2p.ShellClock.X86_64.Linux
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x49,0x89,0xf9], ⟨.mov .q (.reg .r9) (.reg .rdi),3⟩),
   ([0xbf,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rdi) (.imm 1),5⟩),
   ([0x49,0x8d,0x71,0x08], ⟨.lea .q .rsi {base := some .r9, disp := 8},4⟩),
   ([0xb8,0xe4,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 228),5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x75,0x61], ⟨.jcc .ne 97,2⟩),
   ([0x49,0x8b,0x41,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 8}),4⟩),
   ([0xb9,0x40,0x42,0x0f,0x00], ⟨.mov .d (.reg .rcx) (.imm 1000000),5⟩),
   ([0x48,0xf7,0xe1], ⟨.muldiv .mul .q (.reg .rcx),3⟩),
   ([0x49,0x89,0xc0], ⟨.mov .q (.reg .r8) (.reg .rax),3⟩),
   ([0x49,0x8b,0x41,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 16}),4⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0xb9,0xe8,0x03,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 1000),5⟩),
   ([0x48,0xf7,0xf1], ⟨.muldiv .div .q (.reg .rcx),3⟩),
   ([0x4c,0x01,0xc0], ⟨.bin .add .q (.reg .rax) (.reg .r8),3⟩),
   ([0x49,0x89,0x41,0x28], ⟨.mov .q (.mem {base := some .r9, disp := 40}) (.reg .rax),4⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0x48,0xf7,0xf1], ⟨.muldiv .div .q (.reg .rcx),3⟩),
   ([0x49,0x89,0x01], ⟨.mov .q (.mem {base := some .r9}) (.reg .rax),3⟩),
   ([0x31,0xff], ⟨.bin .xor .d (.reg .rdi) (.reg .rdi),2⟩),
   ([0x49,0x8d,0x71,0x08], ⟨.lea .q .rsi {base := some .r9, disp := 8},4⟩),
   ([0xb8,0xe4,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 228),5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x75,0x23], ⟨.jcc .ne 35,2⟩),
   ([0x49,0x8b,0x41,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 8}),4⟩),
   ([0x49,0x89,0x41,0x30], ⟨.mov .q (.mem {base := some .r9, disp := 48}) (.reg .rax),4⟩),
   ([0x49,0x8d,0x79,0x08], ⟨.lea .q .rdi {base := some .r9, disp := 8},4⟩),
   ([0xbe,0x20,0x00,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 32),5⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0xb8,0x3e,0x01,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 318),5⟩),
   ([0x48,0x83,0xf8,0x20], ⟨.bin .cmp .q (.reg .rax) (.imm 32),4⟩),
   ([0x75,0x03], ⟨.jcc .ne 3,2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0xc3], ⟨.ret,1⟩),
   ([0xb8,0x08,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 8),5⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := [0x49,0x89,0xf9,0xbf,0x01,0x00,0x00,0x00,0x49,0x8d,0x71,0x08,0xb8,0xe4,0x00,0x00,
   0x00,0x0f,0x05,0x48,0x85,0xc0,0x75,0x61,0x49,0x8b,0x41,0x08,0xb9,0x40,0x42,0x0f,
   0x00,0x48,0xf7,0xe1,0x49,0x89,0xc0,0x49,0x8b,0x41,0x10,0x31,0xd2,0xb9,0xe8,0x03,
   0x00,0x00,0x48,0xf7,0xf1,0x4c,0x01,0xc0,0x49,0x89,0x41,0x28,0x31,0xd2,0x48,0xf7,
   0xf1,0x49,0x89,0x01,0x31,0xff,0x49,0x8d,0x71,0x08,0xb8,0xe4,0x00,0x00,0x00,0x0f,
   0x05,0x48,0x85,0xc0,0x75,0x23,0x49,0x8b,0x41,0x08,0x49,0x89,0x41,0x30,0x49,0x8d,
   0x79,0x08,0xbe,0x20,0x00,0x00,0x00,0x31,0xd2,0xb8,0x3e,0x01,0x00,0x00,0x0f,0x05,
   0x48,0x83,0xf8,0x20,0x75,0x03,0x31,0xc0,0xc3,0xb8,0x08,0x00,0x00,0x00,0xc3]
def offsets : List Nat := [0,3,8,12,19,22,24,28,33,36,39,43,45,50,53,56,60,62,65,68,70,74,81,84,86,90,94,98,103,105,112,116,118,120,121,126]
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
      [3, 8, 12, 17, 22, 24, 28, 33, 36, 39, 43, 45, 50, 53, 56, 60, 62, 65, 68, 70, 74, 79, 84, 86, 90, 94, 98, 103, 105, 110, 116, 118, 120, 121, 126, 127] := by decide +kernel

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

end Libp2p.ShellClock.X86_64.Linux
