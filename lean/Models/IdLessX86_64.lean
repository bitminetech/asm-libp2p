import X86.Semantics
import Reference.IdLess

namespace Libp2p.IdLess.X86_64

open X86


def backJump : Val := BitVec.ofNat 64 0xffffffffffffffe2

def backInstr : Instr := ⟨.jmp (.rel backJump), 2⟩

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x36], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x8b, 0x09], ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩),
   ([0x4d, 0x89, 0xc2], ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩),
   ([0x49, 0x89, 0xf0], ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩),
   ([0x49, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x4c, 0x0f, 0x47, 0xc1], ⟨.cmov .a .q .r8 (.reg .rcx), 4⟩),
   ([0x4d, 0x85, 0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x74, 0x19], ⟨.jcc .e 25, 2⟩),
   ([0x0f, 0xb6, 0x07], ⟨.movx .zero .d .b .rax (.mem {base := some .rdi}), 3⟩),
   ([0x44, 0x0f, 0xb6, 0x0a], ⟨.movx .zero .d .b .r9 (.mem {base := some .rdx}), 4⟩),
   ([0x48, 0xff, 0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0x48, 0xff, 0xc2], ⟨.un .inc .q (.reg .rdx), 3⟩),
   ([0x44, 0x39, 0xc8], ⟨.bin .cmp .d (.reg .rax) (.reg .r9), 3⟩),
   ([0x72, 0x10], ⟨.jcc .b 16, 2⟩),
   ([0x77, 0x0a], ⟨.jcc .a 10, 2⟩),
   ([0x49, 0xff, 0xc8], ⟨.un .dec .q (.reg .r8), 3⟩),
   ([0xeb, 0xe2], backInstr),
   ([0x48, 0x39, 0xce], ⟨.bin .cmp .q (.reg .rsi) (.reg .rcx), 3⟩),
   ([0x72, 0x04], ⟨.jcc .b 4, 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xeb, 0x05], ⟨.jmp (.rel 5), 2⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x49, 0x89, 0x02], ⟨.mov .q (.mem {base := some .r10}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 9, 12, 15, 19, 22, 24, 27, 31, 34, 37, 40, 42, 44, 47, 49, 52, 54, 56, 58, 63, 66, 68]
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

end Libp2p.IdLess.X86_64
