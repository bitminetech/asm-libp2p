import X86.Semantics
import Reference.ShellUdpSocket
import Proofs.Baseline

namespace Libp2p.ShellUdpSocket.X86_64.MacOS
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi),4⟩),
   ([0x48,0x8b,0x3f], ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}),3⟩),
   ([0xbe,0x02,0x00,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 2),5⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩),
   ([0xe8,0x4c,0x00,0x00,0x00], ⟨.call (.rel 76),5⟩),
   ([0x48,0x63,0xc0], ⟨.movx .sign .q .d .rax (.reg .rax),3⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}),4⟩),
   ([0x48,0x89,0x07], ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax),3⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)),4⟩),
   ([0x74,0x16], ⟨.jcc .e 22,2⟩),
   ([0x48,0x8d,0x77,0x28], ⟨.lea .q .rsi {base := some .rdi, disp := 40},4⟩),
   ([0xe8,0x10,0xfe,0xff,0xff], ⟨.call (.rel (-496)),5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}),4⟩),
   ([0x48,0x8b,0x47,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 40}),4⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x74,0x1f], ⟨.jcc .e 31,2⟩),
   ([0xe8,0x26,0x00,0x00,0x00], ⟨.call (.rel 38),5⟩),
   ([0x8b,0x00], ⟨.mov .d (.reg .rax) (.mem {base := some .rax}),2⟩),
   ([0x48,0xf7,0xd8], ⟨.un .neg .q (.reg .rax),3⟩),
   ([0x48,0x8b,0x14,0x24], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}),4⟩),
   ([0x48,0x8b,0x3a], ⟨.mov .q (.reg .rdi) (.mem {base := some .rdx}),3⟩),
   ([0x48,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax),3⟩),
   ([0x48,0x83,0xff,0xff], ⟨.bin .cmp .q (.reg .rdi) (.imm (-1)),4⟩),
   ([0x74,0x05], ⟨.jcc .e 5,2⟩),
   ([0xe8,0x11,0x00,0x00,0x00], ⟨.call (.rel 17),5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x83,0xc4,0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,8,11,16,18,23,26,30,33,37,39,43,48,52,56,59,61,66,68,71,75,78,81,85,87,92,94,98]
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

end Libp2p.ShellUdpSocket.X86_64.MacOS
