import X86.Semantics
import Models.NoiseOutImage

namespace Libp2p.NoiseOut.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x4c, 0x8b, 0x87, 0x98, 0x00, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 152}), 7⟩),
   ([0x48, 0x8b, 0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0xb8, 0x00, 0x03, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 768), 5⟩),
   ([0x4c, 0x29, 0xc0], ⟨.bin .sub .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x48, 0x39, 0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩),
   ([0x77, 0x21], ⟨.jcc .a 33, 2⟩),
   ([0x4c, 0x01, 0xc1], ⟨.bin .add .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x48, 0x89, 0x8f, 0x98, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 152}) (.reg .rcx), 7⟩),
   ([0x48, 0xf7, 0x47, 0x08, 0x40, 0x00, 0x00, 0x00], ⟨.bin .test .q (.mem {base := some .rdi, disp := 8}) (.imm 64), 8⟩),
   ([0x75, 0x07], ⟨.jcc .ne 7, 2⟩),
   ([0x48, 0x89, 0x8f, 0x58, 0x06, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 1624}) (.reg .rcx), 7⟩),
   ([0x4c, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

theorem linkedImage : image = x86Image := by decide +kernel

def offsets : List Nat := [0, 7, 10, 15, 18, 21, 23, 26, 33, 41, 43, 50, 53, 55, 56, 61]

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

end Libp2p.NoiseOut.X86_64
