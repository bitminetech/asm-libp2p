import X86.Semantics
import Models.QuicNeedImage

namespace Libp2p.QuicNeed.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x4f, 0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48, 0x83, 0xf9, 0x01], ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x75, 0x05], ⟨.jcc .ne 5, 2⟩),
   ([0x48, 0x8b, 0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0}), 3⟩),
   ([0xeb, 0x3c], ⟨.jmp (.rel 60), 2⟩),
   ([0x48, 0x83, 0xf9, 0x07], ⟨.bin .cmp .q (.reg .rcx) (.imm 7), 4⟩),
   ([0x75, 0x0e], ⟨.jcc .ne 14, 2⟩),
   ([0x48, 0x8b, 0x47, 0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩),
   ([0x48, 0xc1, 0xe0, 0x04], ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩),
   ([0x48, 0x83, 0xc0, 0x40], ⟨.bin .add .q (.reg .rax) (.imm 64), 4⟩),
   ([0xeb, 0x28], ⟨.jmp (.rel 40), 2⟩),
   ([0x48, 0x83, 0xf9, 0x02], ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩),
   ([0x75, 0x04], ⟨.jcc .ne 4, 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xeb, 0x1e], ⟨.jmp (.rel 30), 2⟩),
   ([0x48, 0x83, 0xf9, 0x03], ⟨.bin .cmp .q (.reg .rcx) (.imm 3), 4⟩),
   ([0x74, 0x13], ⟨.jcc .e 19, 2⟩),
   ([0x48, 0x83, 0xf9, 0x04], ⟨.bin .cmp .q (.reg .rcx) (.imm 4), 4⟩),
   ([0x74, 0x0d], ⟨.jcc .e 13, 2⟩),
   ([0x48, 0x83, 0xf9, 0x05], ⟨.bin .cmp .q (.reg .rcx) (.imm 5), 4⟩),
   ([0x74, 0x07], ⟨.jcc .e 7, 2⟩),
   ([0xb8, 0x00, 0x04, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1024), 5⟩),
   ([0xeb, 0x05], ⟨.jmp (.rel 5), 2⟩),
   ([0xb8, 0x00, 0x40, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 16384), 5⟩),
   ([0x48, 0x89, 0x06], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

theorem linkedImage : image = x86Image := by decide +kernel

def offsets : List Nat := [0, 4, 8, 10, 13, 15, 19, 21, 25, 29, 33, 35, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 68, 70, 75, 78, 80]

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

end Libp2p.QuicNeed.X86_64
