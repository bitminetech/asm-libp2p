import X86.Semantics
import Reference.ConnSendClose
import Models.HeapFreeX86_64Contract

namespace Libp2p.ConnSendClose.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x47,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48,0xa9,0x00,0x04,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 1024), 6⟩),
   ([0x75,0x40], ⟨.jcc .ne 64, 2⟩),
   ([0x4c,0x8b,0x06], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 0}), 3⟩),
   ([0x4c,0x8b,0x4e,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x8b,0x4e,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x49,0x01,0xc9], ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩),
   ([0x4d,0x29,0xc8], ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x49,0x83,0xf8,0x18], ⟨.bin .cmp .q (.reg .r8) (.imm 24), 4⟩),
   ([0x72,0x29], ⟨.jcc .b 41, 2⟩),
   ([0x49,0x01,0xf1], ⟨.bin .add .q (.reg .r9) (.reg .rsi), 3⟩),
   ([0x48,0x83,0xc1,0x18], ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩),
   ([0x48,0x8b,0x12], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := 0}), 3⟩),
   ([0x48,0x89,0x4e,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rcx), 4⟩),
   ([0x49,0xc7,0x01,0x18,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r9, disp := 0}) (.imm 24), 7⟩),
   ([0x49,0xc7,0x41,0x08,0x05,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.imm 5), 8⟩),
   ([0x49,0x89,0x51,0x10], ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rdx), 4⟩),
   ([0x48,0x25,0xff,0xfd,0xff,0xff], ⟨.bin .and .q (.reg .rax) (.imm 0xfffffffffffffdff), 6⟩),
   ([0xeb,0x06], ⟨.jmp (.rel 6), 2⟩),
   ([0x48,0x0d,0x00,0x02,0x00,0x00], ⟨.bin .or .q (.reg .rax) (.imm 512), 6⟩),
   ([0x48,0x89,0x47,0x08], ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 10, 12, 15, 19, 23, 26, 29, 33, 35, 38, 42, 45, 49, 56, 64, 68, 74, 76, 82, 86, 88]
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

end Libp2p.ConnSendClose.X86_64
