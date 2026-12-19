import X86.Semantics
import Reference.ScoreMeshLeave
import Models.HeapFreeX86_64Contract

namespace Libp2p.ScoreMeshLeave.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x01], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x58], ⟨.jcc .e 88, 2⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x50], ⟨.jcc .e 80, 2⟩),
   ([0x48,0x8b,0x46,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0xa9,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩),
   ([0x74,0x44], ⟨.jcc .e 68, 2⟩),
   ([0x48,0x8b,0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩),
   ([0x48,0xa9,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩),
   ([0x74,0x39], ⟨.jcc .e 57, 2⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x2b,0x47,0x08], ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48,0x3b,0x86,0x98,0x01,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := 408}), 7⟩),
   ([0x76,0x29], ⟨.jcc .be 41, 2⟩),
   ([0xf2,0x0f,0x10,0x47,0x20], ⟨.vmovsld .q .x0 {base := some .rdi, disp := 32}, 5⟩),
   ([0xf2,0x0f,0x10,0x8e,0x88,0x01,0x00,0x00], ⟨.vmovsld .q .x1 {base := some .rsi, disp := 392}, 8⟩),
   ([0x66,0x0f,0x2e,0xc8], ⟨.vcomis false .q .x1 .x0, 4⟩),
   ([0x76,0x16], ⟨.jcc .be 22, 2⟩),
   ([0xf2,0x0f,0x5c,0xc8], ⟨.varith .sub .q .x1 .x0, 4⟩),
   ([0xf2,0x0f,0x59,0xc9], ⟨.varith .mul .q .x1 .x1, 4⟩),
   ([0xf2,0x0f,0x10,0x47,0x28], ⟨.vmovsld .q .x0 {base := some .rdi, disp := 40}, 5⟩),
   ([0xf2,0x0f,0x58,0xc8], ⟨.varith .add .q .x1 .x0, 4⟩),
   ([0xf2,0x0f,0x11,0x4f,0x28], ⟨.vmovsst .q {base := some .rdi, disp := 40} .x1, 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 8, 11, 14, 16, 20, 26, 28, 31, 37, 39, 42, 46, 53, 55, 60, 68, 72, 74, 78, 82, 87, 91, 96, 98]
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

end Libp2p.ScoreMeshLeave.X86_64
