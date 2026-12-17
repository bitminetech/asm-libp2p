import X86.Semantics
import Reference.ShellInit
import Proofs.Baseline

namespace Libp2p.ShellInit.X86_64.Windows
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56),4⟩),
   ([0x48,0x89,0x74,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi),5⟩),
   ([0x48,0x89,0xe6], ⟨.mov .q (.reg .rsi) (.reg .rsp),3⟩),
   ([0xe8,0x1f,0xff,0xff,0xff], ⟨.call (.rel (-225)),5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x0f,0x85,0x8c,0x00,0x00,0x00], ⟨.jcc .ne 140,6⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1),5⟩),
   ([0x48,0x8b,0x7c,0x24,0x30], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}),5⟩),
   ([0x48,0x8b,0x0f], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}),3⟩),
   ([0x48,0x3b,0x0c,0x24], ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsp}),4⟩),
   ([0x72,0x79], ⟨.jcc .b 121,2⟩),
   ([0x48,0xc7,0xc2,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .rdx) (.imm (-1)),7⟩),
   ([0x48,0x8d,0x77,0x28], ⟨.lea .q .rsi {base := some .rdi, disp := 40},4⟩),
   ([0xb9,0x1c,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 28),5⟩),
   ([0x48,0x89,0x16], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rdx),3⟩),
   ([0x48,0x83,0xc6,0x08], ⟨.bin .add .q (.reg .rsi) (.imm 8),4⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩),
   ([0x75,0xf3], ⟨.jcc .ne (-13),2⟩),
   ([0x48,0x8b,0x4c,0x24,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}),5⟩),
   ([0x4c,0x8b,0x44,0x24,0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}),5⟩),
   ([0x4c,0x8b,0x4c,0x24,0x18], ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 24}),5⟩),
   ([0x4c,0x8b,0x54,0x24,0x20], ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}),5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x89,0x4f,0x08], ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rcx),4⟩),
   ([0x4c,0x89,0x47,0x10], ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .r8),4⟩),
   ([0x4c,0x89,0x4f,0x18], ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .r9),4⟩),
   ([0x48,0x89,0x47,0x20], ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax),4⟩),
   ([0x4c,0x89,0x57,0x50], ⟨.mov .q (.mem {base := some .rdi, disp := 80}) (.reg .r10),4⟩),
   ([0x48,0x89,0x77,0x58], ⟨.mov .q (.mem {base := some .rdi, disp := 88}) (.reg .rsi),4⟩),
   ([0x48,0x89,0x47,0x60], ⟨.mov .q (.mem {base := some .rdi, disp := 96}) (.reg .rax),4⟩),
   ([0x48,0x01,0xfe], ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩),
   ([0x48,0x89,0x16], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rdx),3⟩),
   ([0x48,0x89,0x46,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax),4⟩),
   ([0x48,0x89,0x46,0x18], ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax),4⟩),
   ([0x4c,0x01,0xce], ⟨.bin .add .q (.reg .rsi) (.reg .r9),3⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩),
   ([0x75,0xec], ⟨.jcc .ne (-20),2⟩),
   ([0x48,0x89,0x47,0x48], ⟨.mov .q (.mem {base := some .rdi, disp := 72}) (.reg .rax),4⟩),
   ([0x48,0x8b,0x7c,0x24,0x30], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}),5⟩),
   ([0xe8,0xea,0xfa,0xff,0xff], ⟨.call (.rel (-1302)),5⟩),
   ([0x48,0x83,0xc4,0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,9,12,17,20,26,31,36,39,43,45,52,56,61,64,68,72,74,79,84,89,94,99,101,105,109,113,117,121,125,129,132,135,139,143,146,150,152,156,161,166,170]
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

end Libp2p.ShellInit.X86_64.Windows
