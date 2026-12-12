import X86.Semantics
import Reference.QReason

namespace Libp2p.QReason.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x3f], ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩),
   ([0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0xba, 0x03, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rdx) (.imm 3), 5⟩),
   ([0x48, 0x83, 0xff, 0x06], ⟨.bin .cmp .q (.reg .rdi) (.imm 6), 4⟩),
   ([0x48, 0x0f, 0x44, 0xc2], ⟨.cmov .e .q .rax (.reg .rdx), 4⟩),
   ([0xba, 0x04, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rdx) (.imm 4), 5⟩),
   ([0x48, 0x83, 0xff, 0x08], ⟨.bin .cmp .q (.reg .rdi) (.imm 8), 4⟩),
   ([0x48, 0x0f, 0x44, 0xc2], ⟨.cmov .e .q .rax (.reg .rdx), 4⟩),
   ([0xba, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rdx) (.imm 1), 5⟩),
   ([0x48, 0x83, 0xff, 0x04], ⟨.bin .cmp .q (.reg .rdi) (.imm 4), 4⟩),
   ([0x48, 0x0f, 0x44, 0xc2], ⟨.cmov .e .q .rax (.reg .rdx), 4⟩),
   ([0x48, 0x89, 0x06], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 8, 13, 17, 21, 26, 30, 34, 39, 43, 47, 50, 52]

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

end Libp2p.QReason.X86_64
