import X86.Semantics
import Reference.Hash

namespace Libp2p.Hash.X86_64

open X86


def backJump : Val := -23

def backInstr : Instr := ⟨.jmp (.rel backJump), 2⟩

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x36], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0xb8, 0x25, 0x23, 0x22, 0x84, 0xe4, 0x9c, 0xf2, 0xcb], ⟨.mov .q (.reg .rax) (.imm offsetBasis), 10⟩),
   ([0x49, 0xb8, 0xb3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.imm prime), 10⟩),
   ([0x48, 0x85, 0xf6], ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩),
   ([0x74, 0x12], ⟨.jcc .e 18, 2⟩),
   ([0x0f, 0xb6, 0x0f], ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi}), 3⟩),
   ([0x48, 0x31, 0xc8], ⟨.bin .xor .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x49, 0x0f, 0xaf, 0xc0], ⟨.imulr .q .rax (.reg .r8) none, 4⟩),
   ([0x48, 0xff, 0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0x48, 0xff, 0xce], ⟨.un .dec .q (.reg .rsi), 3⟩),
   ([0xeb, 0xe9], backInstr),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 13, 23, 26, 28, 31, 34, 38, 41, 44, 46, 49, 51]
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

end Libp2p.Hash.X86_64
