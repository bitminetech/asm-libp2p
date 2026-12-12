import X86.Semantics
import Reference.QStreamOf

namespace Libp2p.QStreamOf.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x4c, 0x8b, 0x06], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x44, 0x89, 0xc1], ⟨.mov .d (.reg .rcx) (.reg .r8), 3⟩),
   ([0x4c, 0x8b, 0x8f, 0x28, 0x05, 0x00, 0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1320}), 7⟩),
   ([0x4c, 0x39, 0xc9], ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩),
   ([0x73, 0x2e], ⟨.jcc .ae 46, 2⟩),
   ([0x48, 0x8b, 0xb7, 0xd0, 0x05, 0x00, 0x00], ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := 1488}), 7⟩),
   ([0x48, 0x01, 0xfe], ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩),
   ([0x8b, 0x04, 0x8e], ⟨.mov .d (.reg .rax) (.mem {base := some .rsi, index := some .rcx, scale := .s4}), 3⟩),
   ([0x4c, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x73, 0x1c], ⟨.jcc .ae 28, 2⟩),
   ([0x48, 0x69, 0xc0, 0x70, 0x01, 0x00, 0x00], ⟨.imulr .q .rax (.reg .rax) (some 368), 7⟩),
   ([0x48, 0x03, 0x87, 0x20, 0x05, 0x00, 0x00], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1312}), 7⟩),
   ([0x83, 0x7c, 0x07, 0x04, 0x00], ⟨.bin .cmp .d (.mem {base := some .rdi, index := some .rax, disp := 4}) (.imm 0), 5⟩),
   ([0x74, 0x07], ⟨.jcc .e 7, 2⟩),
   ([0x4c, 0x3b, 0x44, 0x07, 0x10], ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, index := some .rax, disp := 16}), 5⟩),
   ([0x74, 0x02], ⟨.jcc .e 2, 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 13, 16, 18, 25, 28, 31, 34, 36, 43, 50, 55, 57, 62, 64, 66, 69, 71]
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

end Libp2p.QStreamOf.X86_64
