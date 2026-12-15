import X86.Semantics
import Reference.StreamReset
import Models.HeapFreeX86_64Contract

namespace Libp2p.StreamReset.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x18], ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩),
   ([0x48,0x89,0x7c,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdi), 5⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x89,0x4c,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩),
   ([0x48,0x8b,0x51,0x58], ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 88}), 4⟩),
   ([0x48,0x83,0xfa,0xff], ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩),
   ([0x74,0x20], ⟨.jcc .e 32, 2⟩),
   ([0x48,0x8b,0x04,0x17], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx}), 4⟩),
   ([0x48,0x89,0x41,0x58], ⟨.mov .q (.mem {base := some .rcx, disp := 88}) (.reg .rax), 4⟩),
   ([0x48,0x89,0x14,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩),
   ([0x48,0x89,0xe6], ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩),
   ([0xe8,0x9e,0x71,0xff,0xff], ⟨.call (.rel (-36450)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x08], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0xeb,0xd6], ⟨.jmp (.rel (-42)), 2⟩),
   ([0x48,0x89,0x51,0x60], ⟨.mov .q (.mem {base := some .rcx, disp := 96}) (.reg .rdx), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x89,0x41,0x68], ⟨.mov .q (.mem {base := some .rcx, disp := 104}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x51,0x18], ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 24}), 4⟩),
   ([0x48,0x83,0xca,0x20], ⟨.bin .or .q (.reg .rdx) (.imm 32), 4⟩),
   ([0x48,0x81,0xe2,0x7f,0xff,0xff,0xff], ⟨.bin .and .q (.reg .rdx) (.imm (-129)), 7⟩),
   ([0x48,0x89,0x51,0x18], ⟨.mov .q (.mem {base := some .rcx, disp := 24}) (.reg .rdx), 4⟩),
   ([0x48,0x83,0xc4,0x18], ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 9, 12, 15, 20, 24, 28, 30, 34, 38, 42, 45, 50, 55, 60, 62, 66, 68, 72, 76, 80, 87, 91, 95]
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

end Libp2p.StreamReset.X86_64
