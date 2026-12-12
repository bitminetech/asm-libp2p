import X86.Semantics
import Reference.SeenTail

namespace Libp2p.SeenTail.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x8f, 0x00, 0x06, 0x00, 0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 1536}), 7⟩),
   ([0x48, 0x8b, 0x97, 0xf8, 0x05, 0x00, 0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 1528}), 7⟩),
   ([0x4c, 0x8b, 0x87, 0x60, 0x05, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1376}), 7⟩),
   ([0x48, 0x29, 0xca], ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48, 0x89, 0xd0], ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x48, 0xc1, 0xf8, 0x3f], ⟨.shift .sar .q (.reg .rax) (.imm8 63), 4⟩),
   ([0x4c, 0x21, 0xc0], ⟨.bin .and .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x48, 0x01, 0xc2], ⟨.bin .add .q (.reg .rdx) (.reg .rax), 3⟩),
   ([0x48, 0x6b, 0xd2, 0x60], ⟨.imulr .q .rdx (.reg .rdx) (some 96), 4⟩),
   ([0x48, 0x03, 0x97, 0x58, 0x05, 0x00, 0x00], ⟨.bin .add .q (.reg .rdx) (.mem {base := some .rdi, disp := 1368}), 7⟩),
   ([0x48, 0xf7, 0xd9], ⟨.un .neg .q (.reg .rcx), 3⟩),
   ([0x48, 0xc1, 0xf9, 0x3f], ⟨.shift .sar .q (.reg .rcx) (.imm8 63), 4⟩),
   ([0x48, 0x21, 0xca], ⟨.bin .and .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48, 0x89, 0x16], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rdx), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 14, 21, 24, 27, 31, 34, 37, 41, 48, 51, 55, 58, 61, 63]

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

end Libp2p.SeenTail.X86_64
