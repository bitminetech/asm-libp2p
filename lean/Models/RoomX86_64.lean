import X86.Semantics
import Reference.Room

namespace Libp2p.Room.X86_64

open X86


def fromHeader (offset : Val) : Operand := .mem {base := some .rdi, disp := offset}

def fromReserve : Operand := .mem {base := some .rsi}

def sites : List (List UInt8 × Instr) :=
  [([0x31, 0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48, 0x8b, 0x07], ⟨.mov .q (.reg .rax) (fromHeader 0), 3⟩),
   ([0x48, 0x83, 0xe8, 24], ⟨.bin .sub .q (.reg .rax) (.imm 24), 4⟩),
   ([0x48, 0x0f, 0x42, 0xc1], ⟨.cmov .b .q .rax (.reg .rcx), 4⟩),
   ([0x48, 0x2b, 0x47, 16], ⟨.bin .sub .q (.reg .rax) (fromHeader 16), 4⟩),
   ([0x48, 0x0f, 0x42, 0xc1], ⟨.cmov .b .q .rax (.reg .rcx), 4⟩),
   ([0x48, 0x2b, 0x06], ⟨.bin .sub .q (.reg .rax) fromReserve, 3⟩),
   ([0x48, 0x0f, 0x42, 0xc1], ⟨.cmov .b .q .rax (.reg .rcx), 4⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x48, 0x89, 0xc8], ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 2, 5, 9, 13, 17, 21, 24, 28, 31, 34]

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

end Libp2p.Room.X86_64
