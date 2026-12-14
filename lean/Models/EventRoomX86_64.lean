import X86.Semantics
import Models.EventRoomImage

namespace Libp2p.EventRoom.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x4e, 0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48, 0x83, 0xf9, 0x18], ⟨.bin .cmp .q (.reg .rcx) (.imm 24), 4⟩),
   ([0x75, 0x28], ⟨.jcc .ne 40, 2⟩),
   ([0x4c, 0x8b, 0x8f, 0xe0, 0x05, 0x00, 0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1504}), 7⟩),
   ([0x49, 0x01, 0xf9], ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩),
   ([0x4d, 0x8b, 0x11], ⟨.mov .q (.reg .r10) (.mem {base := some .r9}), 3⟩),
   ([0x49, 0x83, 0xea, 0x18], ⟨.bin .sub .q (.reg .r10) (.imm 24), 4⟩),
   ([0x4d, 0x2b, 0x51, 0x10], ⟨.bin .sub .q (.reg .r10) (.mem {base := some .r9, disp := 16}), 4⟩),
   ([0x45, 0x31, 0xc0], ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩),
   ([0x48, 0xc7, 0xc1, 0xff, 0xff, 0xff, 0xff], ⟨.mov .q (.reg .rcx) (.imm (-1)), 7⟩),
   ([0x4c, 0x3b, 0x16], ⟨.bin .cmp .q (.reg .r10) (.mem {base := some .rsi}), 3⟩),
   ([0x4c, 0x0f, 0x42, 0xc1], ⟨.cmov .b .q .r8 (.reg .rcx), 4⟩),
   ([0xeb, 0x4e], ⟨.jmp (.rel 78), 2⟩),
   ([0x48, 0x83, 0xf9, 0x04], ⟨.bin .cmp .q (.reg .rcx) (.imm 4), 4⟩),
   ([0x75, 0x0e], ⟨.jcc .ne 14, 2⟩),
   ([0x4c, 0x8b, 0x46, 0x18], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x49, 0xc1, 0xe0, 0x04], ⟨.shift .shl .q (.reg .r8) (.imm8 4), 4⟩),
   ([0x49, 0x83, 0xc0, 0x40], ⟨.bin .add .q (.reg .r8) (.imm 64), 4⟩),
   ([0xeb, 0x3a], ⟨.jmp (.rel 58), 2⟩),
   ([0x48, 0x83, 0xf9, 0x15], ⟨.bin .cmp .q (.reg .rcx) (.imm 21), 4⟩),
   ([0x75, 0x14], ⟨.jcc .ne 20, 2⟩),
   ([0x4c, 0x8b, 0x87, 0x38, 0x05, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1336}), 7⟩),
   ([0x49, 0xc1, 0xe0, 0x04], ⟨.shift .shl .q (.reg .r8) (.imm8 4), 4⟩),
   ([0x49, 0x81, 0xc0, 0x20, 0x01, 0x00, 0x00], ⟨.bin .add .q (.reg .r8) (.imm 288), 7⟩),
   ([0xeb, 0x20], ⟨.jmp (.rel 32), 2⟩),
   ([0x48, 0x83, 0xf9, 0x06], ⟨.bin .cmp .q (.reg .rcx) (.imm 6), 4⟩),
   ([0x74, 0x14], ⟨.jcc .e 20, 2⟩),
   ([0x48, 0x83, 0xf9, 0x03], ⟨.bin .cmp .q (.reg .rcx) (.imm 3), 4⟩),
   ([0x74, 0x0e], ⟨.jcc .e 14, 2⟩),
   ([0x48, 0x83, 0xf9, 0x08], ⟨.bin .cmp .q (.reg .rcx) (.imm 8), 4⟩),
   ([0x74, 0x08], ⟨.jcc .e 8, 2⟩),
   ([0x41, 0xb8, 0x00, 0x04, 0x00, 0x00], ⟨.mov .d (.reg .r8) (.imm 1024), 6⟩),
   ([0xeb, 0x06], ⟨.jmp (.rel 6), 2⟩),
   ([0x41, 0xb8, 0x00, 0x40, 0x00, 0x00], ⟨.mov .d (.reg .r8) (.imm 16384), 6⟩),
   ([0x4c, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

theorem linkedImage : image = x86Image := by decide +kernel

def offsets : List Nat := [0, 4, 8, 10, 17, 20, 23, 27, 31, 34, 41, 44, 48, 50, 54, 56, 60, 64, 68, 70, 74, 76, 83, 87, 94, 96, 100, 102, 106, 108, 112, 114, 120, 122, 128, 131, 133]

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

end Libp2p.EventRoom.X86_64
