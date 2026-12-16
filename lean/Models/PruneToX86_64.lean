import X86.Semantics
import Reference.PruneTo

namespace Libp2p.PruneTo.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x68], ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x8b,0x4e,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x8b,0x56,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x4c,0x8b,0x87,0x48,0x05,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1352}), 7⟩),
   ([0x4c,0x0f,0xaf,0xc0], ⟨.imulr .q .r8 (.reg .rax) none, 4⟩),
   ([0x49,0x01,0xc8], ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x4d,0x6b,0xc0,0x40], ⟨.imulr .q .r8 (.reg .r8) (some 64), 4⟩),
   ([0x4c,0x03,0x87,0x50,0x05,0x00,0x00], ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, disp := 1360}), 7⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x4c,0x69,0xc8,0xb8,0x00,0x00,0x00], ⟨.imulr .q .r9 (.reg .rax) (some 184), 7⟩),
   ([0x4c,0x03,0x8f,0x30,0x05,0x00,0x00], ⟨.bin .add .q (.reg .r9) (.mem {base := some .rdi, disp := 1328}), 7⟩),
   ([0x4c,0x69,0xd1,0xc8,0x01,0x00,0x00], ⟨.imulr .q .r10 (.reg .rcx) (some 456), 7⟩),
   ([0x4c,0x03,0x97,0x40,0x05,0x00,0x00], ⟨.bin .add .q (.reg .r10) (.mem {base := some .rdi, disp := 1344}), 7⟩),
   ([0x4c,0x8b,0x5e,0x18], ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x49,0x8b,0x40,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 16}), 4⟩),
   ([0x4c,0x01,0xda], ⟨.bin .add .q (.reg .rdx) (.reg .r11), 3⟩),
   ([0x48,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x48,0x0f,0x47,0xd0], ⟨.cmov .a .q .rdx (.reg .rax), 4⟩),
   ([0x49,0x89,0x50,0x10], ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.reg .rdx), 4⟩),
   ([0x4c,0x89,0x4c,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩),
   ([0x4c,0x89,0x54,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r10), 5⟩),
   ([0x4c,0x89,0x5c,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r11), 5⟩),
   ([0x48,0x8d,0x7c,0x24,0x10], ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩),
   ([0x48,0x8d,0x74,0x24,0x58], ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩),
   ([0xe8,0x41,0xff,0xff,0xff], ⟨.call (.rel (-191)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8d,0x74,0x24,0x18], ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩),
   ([0xe8,0xd3,0xe1,0xff,0xff], ⟨.call (.rel (-7725)), 5⟩),
   ([0x48,0x83,0xc4,0x68], ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 11, 15, 19, 26, 30, 33, 37, 44, 47, 54, 61, 68, 75, 79, 83, 86, 89, 93, 97, 102, 107, 112, 117, 122, 127, 131, 136, 141, 145]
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

end Libp2p.PruneTo.X86_64
