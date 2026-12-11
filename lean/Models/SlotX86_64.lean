import X86.Semantics
import Reference.Slot

namespace Libp2p.Slot.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x4c, 0x8b, 0x02], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx}), 3⟩),
   ([0x45, 0x89, 0xc1], ⟨.mov .d (.reg .r9) (.reg .r8), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x4c, 0x3b, 0x4e, 0x08], ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x73, 0x1e], ⟨.jcc .ae 30, 2⟩),
   ([0x4c, 0x0f, 0xaf, 0x4e, 0x10], ⟨.imulr .q .r9 (.mem {base := some .rsi, disp := 16}) none, 5⟩),
   ([0x4c, 0x03, 0x0e], ⟨.bin .add .q (.reg .r9) (.mem {base := some .rsi}), 3⟩),
   ([0x4e, 0x8b, 0x14, 0x0f], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, index := some .r9}), 4⟩),
   ([0x49, 0xc1, 0xe8, 0x20], ⟨.shift .shr .q (.reg .r8) (.imm8 32), 4⟩),
   ([0x45, 0x39, 0xc2], ⟨.bin .cmp .d (.reg .r10) (.reg .r8), 3⟩),
   ([0x75, 0x09], ⟨.jcc .ne 9, 2⟩),
   ([0x49, 0xc1, 0xea, 0x20], ⟨.shift .shr .q (.reg .r10) (.imm8 32), 4⟩),
   ([0x74, 0x03], ⟨.jcc .e 3, 2⟩),
   ([0x4c, 0x89, 0xc8], ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x48, 0x89, 0x01], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 8, 12, 14, 19, 22, 26, 30, 33, 35, 39, 41, 44, 47, 49]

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

end Libp2p.Slot.X86_64
