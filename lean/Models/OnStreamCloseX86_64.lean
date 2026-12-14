import X86.Semantics
import Reference.OnStreamClose

namespace Libp2p.OnStreamClose.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x46,0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x45,0x89,0xc1], ⟨.mov .d (.reg .r9) (.reg .r8), 3⟩),
   ([0x4c,0x3b,0x8f,0x28,0x05,0x00,0x00], ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdi, disp := 1320}), 7⟩),
   ([0x73,0x40], ⟨.jcc .ae 64, 2⟩),
   ([0x4d,0x69,0xc9,0x70,0x01,0x00,0x00], ⟨.imulr .q .r9 (.reg .r9) (some 368), 7⟩),
   ([0x4c,0x03,0x8f,0x20,0x05,0x00,0x00], ⟨.bin .add .q (.reg .r9) (.mem {base := some .rdi, disp := 1312}), 7⟩),
   ([0x4e,0x8b,0x14,0x0f], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, index := some .r9}), 4⟩),
   ([0x49,0xc1,0xe8,0x20], ⟨.shift .shr .q (.reg .r8) (.imm8 32), 4⟩),
   ([0x45,0x39,0xc2], ⟨.bin .cmp .d (.reg .r10) (.reg .r8), 3⟩),
   ([0x75,0x25], ⟨.jcc .ne 37, 2⟩),
   ([0x49,0xc1,0xea,0x20], ⟨.shift .shr .q (.reg .r10) (.imm8 32), 4⟩),
   ([0x74,0x1f], ⟨.jcc .e 31, 2⟩),
   ([0x4a,0x83,0x7c,0x0f,0x20,0x03], ⟨.bin .cmp .q (.mem {base := some .rdi, index := some .r9, disp := 32}) (.imm 3), 6⟩),
   ([0x75,0x17], ⟨.jcc .ne 23, 2⟩),
   ([0x4a,0x8b,0x4c,0x0f,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, index := some .r9, disp := 24}), 5⟩),
   ([0x48,0xf7,0xc1,0x80,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rcx) (.imm 128), 7⟩),
   ([0x74,0x09], ⟨.jcc .e 9, 2⟩),
   ([0x48,0x83,0xc9,0x08], ⟨.bin .or .q (.reg .rcx) (.imm 8), 4⟩),
   ([0x4a,0x89,0x4c,0x0f,0x18], ⟨.mov .q (.mem {base := some .rdi, index := some .r9, disp := 24}) (.reg .rcx), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 14, 16, 23, 30, 34, 38, 41, 43, 47, 49, 55, 57, 62, 69, 71, 75, 80, 82]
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

end Libp2p.OnStreamClose.X86_64
