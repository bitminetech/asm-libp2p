import X86.Semantics
import Reference.ListOutbound

namespace Libp2p.ListOutbound.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x36], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩),
   ([0x8b, 0x04, 0xb7], ⟨.mov .d (.reg .rax)
      (.mem {base := some .rdi, index := some .rsi, scale := .s4}), 3⟩),
   ([0x48, 0x69, 0xc0, 0xb8, 0, 0, 0], ⟨.imulr .q .rax (.reg .rax) (some 184), 7⟩),
   ([0x48, 0x03, 0x82, 0x30, 0x05, 0, 0],
      ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdx, disp := 1328}), 7⟩),
   ([0x48, 0x01, 0xd0], ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x48, 0x8b, 0x40, 0x48], ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 72}), 4⟩),
   ([0x48, 0x83, 0xe0, 0x01], ⟨.bin .and .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48, 0x89, 0x01], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 13, 20, 23, 27, 31, 34, 36]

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

end Libp2p.ListOutbound.X86_64
