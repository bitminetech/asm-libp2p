import X86.Semantics
import Reference.QFin
import Models.HeapFreeX86_64Contract

namespace Libp2p.QFin.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x52,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := 16}), 4⟩),
   ([0x89,0xd1], ⟨.mov .d (.reg .rcx) (.reg .rdx), 2⟩),
   ([0x4c,0x8b,0x8f,0x28,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1320}), 7⟩),
   ([0x4c,0x39,0xc9], ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩),
   ([0x73,0x35], ⟨.jcc .ae 53, 2⟩),
   ([0x48,0x8b,0x87,0xd0,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1488}), 7⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x8b,0x0c,0x88], ⟨.mov .d (.reg .rcx) (.mem {base := some .rax, index := some .rcx, scale := .s4}), 3⟩),
   ([0x4c,0x39,0xc9], ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩),
   ([0x73,0x23], ⟨.jcc .ae 35, 2⟩),
   ([0x4c,0x69,0xc1,0x70,0x01,0x00,0x00], ⟨.imulr .q .r8 (.reg .rcx) (some 368), 7⟩),
   ([0x4c,0x03,0x87,0x20,0x05,0x00,0x00], ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, disp := 1312}), 7⟩),
   ([0x4c,0x01,0xc7], ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩),
   ([0x4c,0x8b,0x17], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi}), 3⟩),
   ([0x4c,0x89,0xd0], ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x48,0xc1,0xe8,0x20], ⟨.shift .shr .q (.reg .rax) (.imm8 32), 4⟩),
   ([0x74,0x06], ⟨.jcc .e 6, 2⟩),
   ([0x48,0x3b,0x57,0x10], ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x74,0x03], ⟨.jcc .e 3, 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0x49,0xc1,0xe2,0x20], ⟨.shift .shl .q (.reg .r10) (.imm8 32), 4⟩),
   ([0x49,0x09,0xca], ⟨.bin .or .q (.reg .r10) (.reg .rcx), 3⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 6, 13, 16, 18, 25, 28, 31, 34, 36, 43, 50, 53, 56, 59, 63, 65, 69, 71, 73, 74, 78]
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

end Libp2p.QFin.X86_64
