import X86.Semantics
import Models.DecayImage

namespace Libp2p.Decay.X86_64

open X86

def instructions : List Instr :=
  [⟨.vmovsld .q .x1 {base := some .rdi}, 4⟩,
   ⟨.vmovsld .q .x0 {base := some .rsi}, 4⟩,
   ⟨.varith .mul .q .x1 .x0, 4⟩,
   ⟨.vmovsld .q .x2 {base := some .rdx}, 4⟩,
   ⟨.vmovg false .q .x1 .rcx, 5⟩,
   ⟨.mov .q (.reg .rax) (.imm 0x7fffffffffffffff), 10⟩,
   ⟨.bin .and .q (.reg .rcx) (.reg .rax), 3⟩,
   ⟨.vmovg true .q .x3 .rcx, 5⟩,
   ⟨.vcomis false .q .x2 .x3, 4⟩,
   ⟨.jcc .be 4, 2⟩,
   ⟨.vbin .xorpd .x1 .x1, 4⟩,
   ⟨.vmovsst .q {base := some .rdi} .x1, 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 8, 12, 16, 21, 31, 34, 39, 43, 45, 49, 53, 55]

def decode (bytes : List UInt8) : Option Instr :=
  ((encodings.zip instructions).find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

theorem encoded_extents :
    (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
      offsets.drop 1 ++ [image.length] := by
  decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range (image).length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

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

end Libp2p.Decay.X86_64
