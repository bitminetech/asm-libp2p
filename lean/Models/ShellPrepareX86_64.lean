import X86.Semantics
import Reference.ShellPrepare
import Proofs.Baseline

namespace Libp2p.ShellPrepare.X86_64
open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x18], ⟨.bin .sub .q (.reg .rsp) (.imm 24),4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi),4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi),5⟩),
   ([0x48,0x89,0xf1], ⟨.mov .q (.reg .rcx) (.reg .rsi),3⟩),
   ([0x48,0x8d,0x77,0x08], ⟨.lea .q .rsi {base := some .rdi, disp := 8},4⟩),
   ([0x48,0x8d,0x57,0x10], ⟨.lea .q .rdx {base := some .rdi, disp := 16},4⟩),
   ([0xe8,0xb3,0xff,0xff,0xff], ⟨.call (.rel (-77)),5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}),4⟩),
   ([0x48,0x8b,0x4c,0x24,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}),5⟩),
   ([0x48,0x8b,0x01], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x75,0x44], ⟨.jcc .ne 68,2⟩),
   ([0x48,0x8d,0x77,0x18], ⟨.lea .q .rsi {base := some .rdi, disp := 24},4⟩),
   ([0x48,0x8d,0x57,0x20], ⟨.lea .q .rdx {base := some .rdi, disp := 32},4⟩),
   ([0xe8,0x95,0xff,0xff,0xff], ⟨.call (.rel (-107)),5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}),4⟩),
   ([0x48,0x8b,0x4c,0x24,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}),5⟩),
   ([0x48,0x8b,0x01], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩),
   ([0x75,0x26], ⟨.jcc .ne 38,2⟩),
   ([0x48,0x8d,0x4f,0x20], ⟨.lea .q .rcx {base := some .rdi, disp := 32},4⟩),
   ([0x48,0x8b,0x3f], ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}),3⟩),
   ([0xbe,0xff,0xff,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 65535),5⟩),
   ([0xba,0x22,0x10,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 4130),5⟩),
   ([0x41,0xb8,0x04,0x00,0x00,0x00], ⟨.mov .d (.reg .r8) (.imm 4),6⟩),
   ([0xe8,0x11,0x00,0x00,0x00], ⟨.call (.rel 17),5⟩),
   ([0x89,0xc0], ⟨.mov .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x8b,0x4c,0x24,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}),5⟩),
   ([0x48,0x89,0x01], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax),3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩),
   ([0x48,0x83,0xc4,0x18], ⟨.bin .add .q (.reg .rsp) (.imm 24),4⟩),
   ([0xc3], ⟨.ret,1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0,4,8,13,16,20,24,29,33,38,41,44,46,50,54,59,63,68,71,74,76,80,83,88,93,99,104,106,111,114,116,120]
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

end Libp2p.ShellPrepare.X86_64
