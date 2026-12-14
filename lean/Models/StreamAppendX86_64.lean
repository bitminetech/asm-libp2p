import X86.Semantics
import Reference.StreamAppend

namespace Libp2p.StreamAppend.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x16], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x8b,0x76,8], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x4a,0x60], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx, disp := 96}), 4⟩),
   ([0x4c,0x8b,0x42,0x68], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 104}), 4⟩),
   ([0x48,0x8b,0x44,0x37,8], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rsi, disp := 8}), 5⟩),
   ([0x48,0x83,0xf9,0xff], ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩),
   ([0x75,6], ⟨.jcc .ne 6, 2⟩),
   ([0x48,0x89,0x72,0x58], ⟨.mov .q (.mem {base := some .rdx, disp := 88}) (.reg .rsi), 4⟩),
   ([0xeb,4], ⟨.jmp (.rel 4), 2⟩),
   ([0x48,0x89,0x34,0x0f], ⟨.mov .q (.mem {base := some .rdi, index := some .rcx}) (.reg .rsi), 4⟩),
   ([0x48,0x89,0x72,0x60], ⟨.mov .q (.mem {base := some .rdx, disp := 96}) (.reg .rsi), 4⟩),
   ([0x49,0x01,0xc0], ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x4c,0x89,0x42,0x68], ⟨.mov .q (.mem {base := some .rdx, disp := 104}) (.reg .r8), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst
def offsets : List Nat := [0, 3, 7, 10, 14, 18, 23, 27, 29, 33, 35, 39, 43, 46, 50, 52]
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

end Libp2p.StreamAppend.X86_64
