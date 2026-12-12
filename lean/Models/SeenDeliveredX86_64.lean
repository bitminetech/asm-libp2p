import X86.Semantics
import Reference.SeenDelivered

namespace Libp2p.SeenDelivered.X86_64

open X86


def loopDelta : Val := 0xffffffffffffffea#64

def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x4f, 8], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48, 0x8b, 0x3f], ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩),
   ([0x48, 0x85, 0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74, 0x1a], ⟨.jcc .e 26, 2⟩),
   ([0x0f, 0xb7, 6], ⟨.movx .zero .d .w .rax (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x39, 0xf8], ⟨.bin .cmp .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x74, 9], ⟨.jcc .e 9, 2⟩),
   ([0x48, 0x83, 0xc6, 2], ⟨.bin .add .q (.reg .rsi) (.imm 2), 4⟩),
   ([0x48, 0xff, 0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   ([0xeb, 0xea], ⟨.jmp (.rel loopDelta), 2⟩),
   ([0x48, 0xc7, 2, 1, 0, 0, 0], ⟨.mov .q (.mem {base := some .rdx}) (.imm 1), 7⟩),
   ([0xeb, 7], ⟨.jmp (.rel 7), 2⟩),
   ([0x48, 0xc7, 2, 0, 0, 0, 0], ⟨.mov .q (.mem {base := some .rdx}) (.imm 0), 7⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 10, 12, 15, 18, 20, 24, 27, 29, 36, 38, 45, 47]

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

end Libp2p.SeenDelivered.X86_64
