import X86.Semantics
import Reference.PeerOther

namespace Libp2p.PeerOther.X86_64

open X86


def backDelta : Val := -37#64

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x87, 0x10, 5, 0, 0], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1296}), 7⟩),
   ([0x48, 0x8b, 0x8f, 0x18, 5, 0, 0], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 1304}), 7⟩),
   ([0x4c, 0x8b, 6], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x4c, 0x8b, 0x4e, 8], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48, 0x85, 0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74, 0x20], ⟨.jcc .e 32, 2⟩),
   ([0x4c, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x74, 0x10], ⟨.jcc .e 16, 2⟩),
   ([0x83, 0x7c, 7, 4, 6], ⟨.bin .cmp .d (.mem {base := some .rdi, index := some .rax, disp := 4}) (.imm 6), 5⟩),
   ([0x75, 9], ⟨.jcc .ne 9, 2⟩),
   ([0x4c, 0x3b, 0x44, 7, 16], ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, index := some .rax, disp := 16}), 5⟩),
   ([0x75, 2], ⟨.jcc .ne 2, 2⟩),
   ([0xeb, 13], ⟨.jmp (.rel 13), 2⟩),
   ([0x48, 5, 0x90, 6, 0, 0], ⟨.bin .add .q (.reg .rax) (.imm 1680), 6⟩),
   ([0x48, 0xff, 0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   ([0xeb, 0xdb], ⟨.jmp (.rel backDelta), 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x89, 2], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 14, 17, 21, 24, 26, 29, 31, 36, 38, 43, 45, 47, 53, 56, 58, 60, 63, 65]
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

end Libp2p.PeerOther.X86_64
