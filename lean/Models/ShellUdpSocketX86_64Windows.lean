import X86.Semantics
import Reference.ShellUdpSocket
import Proofs.Baseline

namespace Libp2p.ShellUdpSocket.X86_64.Windows
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40),4⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi),5⟩),
   ([0x48,0x8b,0x0f], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}),3⟩),
   ([0xba,0x02,0x00,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 2),5⟩),
   ([0x41,0xb8,0x11,0x00,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 17),6⟩),
   ([0xe8,0xf4,0xa2,0x03,0x00], ⟨.call (.rel 238324),5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0x48,0x89,0x07], ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax),3⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)),4⟩),
   ([0x74,0x16], ⟨.jcc .e 22,2⟩),
   ([0xe8,0x01,0xfe,0xff,0xff], ⟨.call (.rel (-511)),5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x75,0x0c], ⟨.jcc .ne 12,2⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0xe8,0x62,0xff,0xff,0xff], ⟨.call (.rel (-158)),5⟩),
   ([0xeb,0x20], ⟨.jmp (.rel 32),2⟩),
   ([0xe8,0x6b,0xa2,0x03,0x00], ⟨.call (.rel 238187),5⟩),
   ([0x89,0xc0], ⟨.mov .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0xf7,0xd8], ⟨.un .neg .q (.reg .rax),3⟩),
   ([0x48,0x8b,0x54,0x24,0x20], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}),5⟩),
   ([0x48,0x8b,0x0a], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx}),3⟩),
   ([0x48,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax),3⟩),
   ([0x48,0x83,0xf9,0xff], ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)),4⟩),
   ([0x74,0x05], ⟨.jcc .e 5,2⟩),
   ([0xe8,0x90,0xa2,0x03,0x00], ⟨.call (.rel 238224),5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x83,0xc4,0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,9,12,17,23,28,33,36,40,42,47,50,52,57,62,64,69,71,74,79,82,85,89,91,96,98,102]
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

end Libp2p.ShellUdpSocket.X86_64.Windows
