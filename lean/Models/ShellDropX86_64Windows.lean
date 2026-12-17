import X86.Semantics
import Reference.ShellDrop
import Proofs.Baseline

namespace Libp2p.ShellDrop.X86_64.Windows
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40),4⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩),
   ([0x4c,0x8b,0x46,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}),4⟩),
   ([0x4c,0x8b,0x4e,0x10], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}),4⟩),
   ([0xb9,0x20,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 32),5⟩),
   ([0x4d,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .r9),3⟩),
   ([0x4c,0x29,0xc0], ⟨.bin .sub .q (.reg .rax) (.reg .r8),3⟩),
   ([0x48,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩),
   ([0x72,0x45], ⟨.jcc .b 69,2⟩),
   ([0x4c,0x8b,0x57,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 8}),4⟩),
   ([0x48,0x8b,0x12], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩),
   ([0x4c,0x8b,0x1f], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi}),3⟩),
   ([0x49,0x01,0xf0], ⟨.bin .add .q (.reg .r8) (.reg .rsi),3⟩),
   ([0x49,0x01,0xc9], ⟨.bin .add .q (.reg .r9) (.reg .rcx),3⟩),
   ([0x4c,0x89,0x4e,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .r9),4⟩),
   ([0x49,0x89,0x08], ⟨.mov .q (.mem {base := some .r8}) (.reg .rcx),3⟩),
   ([0xb9,0x06,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 6),5⟩),
   ([0x49,0x89,0x48,0x08], ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .rcx),4⟩),
   ([0x4d,0x89,0x50,0x10], ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.reg .r10),4⟩),
   ([0x49,0x89,0x50,0x18], ⟨.mov .q (.mem {base := some .r8, disp := 24}) (.reg .rdx),4⟩),
   ([0x48,0xc7,0x07,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rdi}) (.imm (-1)),7⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x89,0x47,0x10], ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rax),4⟩),
   ([0x48,0x89,0x47,0x18], ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax),4⟩),
   ([0x4c,0x89,0xd9], ⟨.mov .q (.reg .rcx) (.reg .r11),3⟩),
   ([0xe8,0x70,0x9e,0x03,0x00], ⟨.call (.rel 237168),5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0xeb,0x05], ⟨.jmp (.rel 5),2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1),5⟩),
   ([0x48,0x83,0xc4,0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,7,11,15,20,23,26,29,31,35,38,41,44,47,51,54,59,63,67,71,78,80,84,88,91,96,98,100,105,109]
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

end Libp2p.ShellDrop.X86_64.Windows
