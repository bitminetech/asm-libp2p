import X86.Semantics
import Reference.OnPartialScore

namespace Libp2p.OnPartialScore.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x8b,0x8e,0x10,0x01,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 272}), 7⟩),
   ([0x48,0x89,0xca], ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48,0xc1,0xe2,0x20], ⟨.shift .shl .q (.reg .rdx) (.imm8 32), 4⟩),
   ([0x48,0xc1,0xea,0x20], ⟨.shift .shr .q (.reg .rdx) (.imm8 32), 4⟩),
   ([0x48,0x3b,0x97,0x38,0x05,0x00,0x00], ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rdi, disp := 1336}), 7⟩),
   ([0x73,0x71], ⟨.jcc .ae 113, 2⟩),
   ([0x48,0x69,0xc2,0xb8,0x00,0x00,0x00], ⟨.imulr .q .rax (.reg .rdx) (some 184), 7⟩),
   ([0x48,0x03,0x87,0x30,0x05,0x00,0x00], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1328}), 7⟩),
   ([0x48,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48,0xc1,0xe9,0x20], ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩),
   ([0x49,0xb8,0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .r8) (.imm 4294967296), 10⟩),
   ([0x4c,0x01,0xc1], ⟨.bin .add .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x48,0x3b,0x08], ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rax}), 3⟩),
   ([0x75,0x4a], ⟨.jcc .ne 74, 2⟩),
   ([0x48,0x89,0x54,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩),
   ([0x48,0x8d,0x54,0x24,0x20], ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩),
   ([0xe8,0x92,0x54,0xff,0xff], ⟨.call (.rel (-43886)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x20], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩),
   ([0x74,0x30], ⟨.jcc .e 48, 2⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x4c,0x24,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x89,0x18,0x01,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 280}), 7⟩),
   ([0x48,0xc7,0x44,0x24,0x28,0x01,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 1), 9⟩),
   ([0x48,0x8d,0x74,0x24,0x18], ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩),
   ([0x48,0x83,0xf9,0x01], ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x75,0x07], ⟨.jcc .ne 7, 2⟩),
   ([0xe8,0x0e,0xcb,0xff,0xff], ⟨.call (.rel (-13554)), 5⟩),
   ([0xeb,0x05], ⟨.jmp (.rel (5)), 2⟩),
   ([0xe8,0x47,0x07,0x00,0x00], ⟨.call (.rel (1863)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 20, 23, 27, 31, 38, 40, 47, 54, 57, 61, 71, 74, 77, 79, 84, 89, 94, 99, 103, 105, 109, 114, 121, 130, 135, 139, 141, 146, 148, 153, 155, 159]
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

end Libp2p.OnPartialScore.X86_64
