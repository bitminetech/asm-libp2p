import X86.Semantics
import Reference.QEvent

namespace Libp2p.QEvent.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x4c, 0x8b, 0x16], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x8b, 0x76, 0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48, 0x8b, 0x0f], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩),
   ([0x4c, 0x8b, 0x47, 0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x48, 0x83, 0xe9, 0x18], ⟨.bin .sub .q (.reg .rcx) (.imm 24), 4⟩),
   ([0x4c, 0x29, 0xc1], ⟨.bin .sub .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x48, 0x39, 0xf1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rsi), 3⟩),
   ([0x72, 0x25], ⟨.jcc .b 37, 2⟩),
   ([0x4d, 0x8d, 0x48, 0x18], ⟨.lea .q .r9 {base := some .r8, disp := 24}, 4⟩),
   ([0x4a, 0x8d, 0x04, 0x0f], ⟨.lea .q .rax {base := some .rdi, index := some .r9}, 4⟩),
   ([0x49, 0x01, 0xf0], ⟨.bin .add .q (.reg .r8) (.reg .rsi), 3⟩),
   ([0x4c, 0x89, 0x47, 0x10], ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .r8), 4⟩),
   ([0x48, 0xc7, 0x44, 0x30, 0xf8, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rax, index := some .rsi, disp := -8}) (.imm 0), 9⟩),
   ([0x48, 0x89, 0x30], ⟨.mov .q (.mem {base := some .rax}) (.reg .rsi), 3⟩),
   ([0x4c, 0x89, 0x50, 0x08], ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .r10), 4⟩),
   ([0x4c, 0x89, 0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 7, 10, 14, 18, 21, 24, 26, 30, 34, 37, 41, 50, 53, 57, 60, 62, 63, 68]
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

end Libp2p.QEvent.X86_64
