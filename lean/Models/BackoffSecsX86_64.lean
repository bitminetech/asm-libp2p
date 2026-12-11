import X86.Semantics
import Models.BackoffSecs

namespace Libp2p.BackoffSecs.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x4c, 0x8b, 0x07], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩),
   ([0x4c, 0x89, 0xc0], ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x48, 0xc1, 0xe8, 0x03], ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩),
   ([0x48, 0xb9, 0xcf, 0xf7, 0x53, 0xe3, 0xa5, 0x9b, 0xc4, 0x20], ⟨.mov .q (.reg .rcx) (.imm 0x20c49ba5e353f7cf), 10⟩),
   ([0x48, 0xf7, 0xe1], ⟨.muldiv .mul .q (.reg .rcx), 3⟩),
   ([0x48, 0xc1, 0xea, 0x04], ⟨.shift .shr .q (.reg .rdx) (.imm8 4), 4⟩),
   ([0x48, 0x69, 0xca, 0xe8, 0x03, 0x00, 0x00], ⟨.imulr .q .rcx (.reg .rdx) (some 1000), 7⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x4c, 0x39, 0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x0f, 0x95, 0xc0], ⟨.setcc .ne (.reg .rax), 3⟩),
   ([0x48, 0x01, 0xd0], ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x48, 0x89, 0x06], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 10, 20, 23, 27, 34, 36, 39, 42, 45, 48, 50]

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

end Libp2p.BackoffSecs.X86_64
