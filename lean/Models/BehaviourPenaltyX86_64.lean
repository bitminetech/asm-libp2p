import X86.Semantics

namespace Libp2p.BehaviourPenalty.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x78, 0x07], ⟨.jcc .s 7, 2⟩),
   ([0xf2, 0x48, 0x0f, 0x2a, 0xc8], ⟨.vcvtsi2 true true .x1 .rax, 5⟩),
   ([0xeb, 0x15], ⟨.jmp (.rel 21), 2⟩),
   ([0x48, 0x89, 0xc1], ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩),
   ([0x83, 0xe1, 0x01], ⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩),
   ([0x48, 0xd1, 0xe8], ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩),
   ([0x48, 0x09, 0xc8], ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0xf2, 0x48, 0x0f, 0x2a, 0xc8], ⟨.vcvtsi2 true true .x1 .rax, 5⟩),
   ([0xf2, 0x0f, 0x58, 0xc9], ⟨.varith .add .q .x1 .x1, 4⟩),
   ([0xf2, 0x0f, 0x10, 0x07], ⟨.vmovsld .q .x0 {base := some .rdi}, 4⟩),
   ([0xf2, 0x0f, 0x58, 0xc1], ⟨.varith .add .q .x0 .x1, 4⟩),
   ([0xf2, 0x0f, 0x11, 0x07], ⟨.vmovsst .q {base := some .rdi} .x0, 4⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List (BitVec 8) := (sites.flatMap Prod.fst).map UInt8.toBitVec

def offsets : List Nat := [0, 3, 6, 8, 13, 15, 18, 21, 24, 27, 32, 36, 40, 44, 48, 50]

def instructions : List Instr := (sites).map Prod.snd

/-- Match only complete encodings in this program's scoped decode table. -/
def decode (bytes : List UInt8) : Option Instr :=
  ((sites).find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode :
    (offsets).map (fun offset => decode (((sites).flatMap Prod.fst).drop offset)) = (instructions).map some := by
  decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range (image).length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = sites.flatMap Prod.fst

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

end Libp2p.BehaviourPenalty.X86_64
