import X86.Semantics
import Reference.ShellClose
import Proofs.Baseline

namespace Libp2p.ShellClose.X86_64.Windows
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72),4⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi),5⟩),
   ([0x48,0xc7,0x47,0x20,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.imm 0),8⟩),
   ([0x48,0xc7,0x47,0x60,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 96}) (.imm 0),8⟩),
   ([0x48,0x8d,0x77,0x28], ⟨.lea .q .rsi {base := some .rdi, disp := 40},4⟩),
   ([0xb9,0x18,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 24),5⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0x48,0x8b,0x3e], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsi}),3⟩),
   ([0x48,0xc7,0x06,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rsi}) (.imm (-1)),7⟩),
   ([0x48,0x83,0xfa,0x00], ⟨.bin .cmp .q (.reg .rdx) (.imm 0),4⟩),
   ([0x75,0x10], ⟨.jcc .ne 16,2⟩),
   ([0x48,0x83,0xc6,0x08], ⟨.bin .add .q (.reg .rsi) (.imm 8),4⟩),
   ([0x48,0x83,0xf9,0x15], ⟨.bin .cmp .q (.reg .rcx) (.imm 21),4⟩),
   ([0x75,0x11], ⟨.jcc .ne 17,2⟩),
   ([0x48,0x83,0xc6,0x20], ⟨.bin .add .q (.reg .rsi) (.imm 32),4⟩),
   ([0xeb,0x0b], ⟨.jmp (.rel 11),2⟩),
   ([0x48,0xc7,0x46,0x10,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.imm 0),8⟩),
   ([0x48,0x01,0xd6], ⟨.bin .add .q (.reg .rsi) (.reg .rdx),3⟩),
   ([0x48,0x83,0xff,0xff], ⟨.bin .cmp .q (.reg .rdi) (.imm (-1)),4⟩),
   ([0x74,0x26], ⟨.jcc .e 38,2⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi),5⟩),
   ([0x48,0x89,0x4c,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx),5⟩),
   ([0x48,0x89,0x54,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdx),5⟩),
   ([0x48,0x89,0xf9], ⟨.mov .q (.reg .rcx) (.reg .rdi),3⟩),
   ([0xe8,0x24,0x8b,0x03,0x00], ⟨.call (.rel 232228),5⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}),5⟩),
   ([0x48,0x8b,0x4c,0x24,0x30], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}),5⟩),
   ([0x48,0x8b,0x54,0x24,0x38], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 56}),5⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩),
   ([0x75,0xa3], ⟨.jcc .ne (-93),2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0x48,0x83,0xfa,0x00], ⟨.bin .cmp .q (.reg .rdx) (.imm 0),4⟩),
   ([0x75,0x11], ⟨.jcc .ne 17,2⟩),
   ([0x48,0x8b,0x77,0x58], ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := 88}),4⟩),
   ([0x48,0x01,0xfe], ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩),
   ([0x48,0x8b,0x4f,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 8}),4⟩),
   ([0x48,0x8b,0x57,0x18], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 24}),4⟩),
   ([0xeb,0x87], ⟨.jmp (.rel (-121)),2⟩),
   ([0xe8,0xee,0xe5,0xff,0xff], ⟨.call (.rel (-6674)),5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,9,17,25,29,34,36,39,46,50,52,56,60,62,66,68,76,79,83,85,90,95,100,103,108,113,118,123,127,129,134,138,140,144,147,151,155,157,162,164,168]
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

end Libp2p.ShellClose.X86_64.Windows
