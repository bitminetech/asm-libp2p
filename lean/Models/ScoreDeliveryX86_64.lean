import X86.Semantics
import Reference.ScoreDelivery
import Models.HeapFreeX86_64Contract

namespace Libp2p.ScoreDelivery.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x56,0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x8b,0x87,0x98,0x03,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 920}), 7⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x25], ⟨.jcc .e 37, 2⟩),
   ([0x48,0x69,0xca,0xc8,0x01,0x00,0x00], ⟨.imulr .q .rcx (.reg .rdx) (some 456), 7⟩),
   ([0x48,0x03,0x8f,0x40,0x05,0x00,0x00], ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rdi, disp := 1344}), 7⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x01], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x0c], ⟨.jcc .e 12, 2⟩),
   ([0x48,0x8b,0x41,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}), 4⟩),
   ([0x48,0xa9,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩),
   ([0x75,0x03], ⟨.jcc .ne 3, 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0x48,0x8b,0x87,0x48,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1352}), 7⟩),
   ([0x48,0x0f,0xaf,0x06], ⟨.imulr .q .rax (.mem {base := some .rsi}) none, 4⟩),
   ([0x48,0x01,0xd0], ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x48,0x6b,0xc0,0x40], ⟨.imulr .q .rax (.reg .rax) (some 64), 4⟩),
   ([0x48,0x03,0x87,0x50,0x05,0x00,0x00], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1360}), 7⟩),
   ([0x48,0x01,0xc7], ⟨.bin .add .q (.reg .rdi) (.reg .rax), 3⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0xf0,0x3f], ⟨.mov .q (.reg .rax) (.imm 0x3ff0000000000000), 10⟩),
   ([0x66,0x48,0x0f,0x6e,0xd0], ⟨.vmovg true .q .x2 .rax, 5⟩),
   ([0x48,0x8b,0x46,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x2e], ⟨.jcc .e 46, 2⟩),
   ([0xf2,0x0f,0x10,0x47,0x18], ⟨.vmovsld .q .x0 {base := some .rdi, disp := 24}, 5⟩),
   ([0xf2,0x0f,0x58,0xc2], ⟨.varith .add .q .x0 .x2, 4⟩),
   ([0xf2,0x0f,0x10,0x99,0x70,0x01,0x00,0x00], ⟨.vmovsld .q .x3 {base := some .rcx, disp := 368}, 8⟩),
   ([0x66,0x0f,0x2e,0xc3], ⟨.vcomis false .q .x0 .x3, 4⟩),
   ([0x7a,0x08], ⟨.jcc .p 8, 2⟩),
   ([0x75,0x0c], ⟨.jcc .ne 12, 2⟩),
   ([0x66,0x0f,0x56,0xc3], ⟨.vbin .orpd .x0 .x3, 4⟩),
   ([0xeb,0x0a], ⟨.jmp (.rel 10), 2⟩),
   ([0xf2,0x0f,0x58,0xc3], ⟨.varith .add .q .x0 .x3, 4⟩),
   ([0xeb,0x04], ⟨.jmp (.rel 4), 2⟩),
   ([0xf2,0x0f,0x5d,0xc3], ⟨.vminmax false .q .x0 .x3, 4⟩),
   ([0xf2,0x0f,0x11,0x47,0x18], ⟨.vmovsst .q {base := some .rdi, disp := 24} .x0, 5⟩),
   ([0x48,0x8b,0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩),
   ([0x48,0xa9,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩),
   ([0x74,0x2e], ⟨.jcc .e 46, 2⟩),
   ([0xf2,0x0f,0x10,0x47,0x20], ⟨.vmovsld .q .x0 {base := some .rdi, disp := 32}, 5⟩),
   ([0xf2,0x0f,0x58,0xc2], ⟨.varith .add .q .x0 .x2, 4⟩),
   ([0xf2,0x0f,0x10,0x99,0x90,0x01,0x00,0x00], ⟨.vmovsld .q .x3 {base := some .rcx, disp := 400}, 8⟩),
   ([0x66,0x0f,0x2e,0xc3], ⟨.vcomis false .q .x0 .x3, 4⟩),
   ([0x7a,0x08], ⟨.jcc .p 8, 2⟩),
   ([0x75,0x0c], ⟨.jcc .ne 12, 2⟩),
   ([0x66,0x0f,0x56,0xc3], ⟨.vbin .orpd .x0 .x3, 4⟩),
   ([0xeb,0x0a], ⟨.jmp (.rel 10), 2⟩),
   ([0xf2,0x0f,0x58,0xc3], ⟨.varith .add .q .x0 .x3, 4⟩),
   ([0xeb,0x04], ⟨.jmp (.rel 4), 2⟩),
   ([0xf2,0x0f,0x5d,0xc3], ⟨.vminmax false .q .x0 .x3, 4⟩),
   ([0xf2,0x0f,0x11,0x47,0x20], ⟨.vmovsst .q {base := some .rdi, disp := 32} .x0, 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 11, 14, 16, 23, 30, 33, 36, 39, 41, 45, 51, 53, 55, 56, 63, 67, 70, 74, 81, 84, 94, 99, 103, 106, 108, 113, 117, 125, 129, 131, 133, 137, 139, 143, 145, 149, 154, 157, 163, 165, 170, 174, 182, 186, 188, 190, 194, 196, 200, 202, 206, 211, 213]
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

end Libp2p.ScoreDelivery.X86_64
