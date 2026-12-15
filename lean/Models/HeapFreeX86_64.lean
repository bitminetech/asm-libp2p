import X86.Semantics
import Reference.HeapFree
import Models.PeerReleaseX86_64Contract

namespace Libp2p.HeapFree.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x16], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x0f,0x84,0xba,0x00,0x00,0x00], ⟨.jcc .e 186, 6⟩),
   ([0x48,0x8b,0xb7,0xb8,0x05,0x00,0x00], ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := 1464}), 7⟩),
   ([0x48,0x29,0xf2], ⟨.bin .sub .q (.reg .rdx) (.reg .rsi), 3⟩),
   ([0x48,0x83,0xea,0x10], ⟨.bin .sub .q (.reg .rdx) (.imm 16), 4⟩),
   ([0x48,0x01,0xfe], ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x0c,0x16], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, index := some .rdx}), 4⟩),
   ([0x41,0xba,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .r10) (.imm 1), 6⟩),
   ([0x49,0xd3,0xe2], ⟨.shift .shl .q (.reg .r10) .cl, 3⟩),
   ([0x4c,0x29,0x97,0xb8,0x07,0x00,0x00], ⟨.bin .sub .q (.mem {base := some .rdi, disp := 1976}) (.reg .r10), 7⟩),
   ([0x4c,0x8d,0x84,0xcf,0x38,0x06,0x00,0x00], ⟨.lea .q .r8 {base := some .rdi, index := some .rcx, scale := .s8, disp := 1592}, 8⟩),
   ([0x49,0xb9,0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .r9) (.imm 4294967296), 10⟩),
   ([0x49,0x01,0xc9], ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩),
   ([0x48,0x8b,0xbf,0xc0,0x05,0x00,0x00], ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi, disp := 1472}), 7⟩),
   ([0x49,0x39,0xfa], ⟨.bin .cmp .q (.reg .r10) (.reg .rdi), 3⟩),
   ([0x74,0x4f], ⟨.jcc .e 79, 2⟩),
   ([0x49,0x89,0xd3], ⟨.mov .q (.reg .r11) (.reg .rdx), 3⟩),
   ([0x4d,0x31,0xd3], ⟨.bin .xor .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x4a,0x8b,0x04,0x1e], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, index := some .r11}), 4⟩),
   ([0x4c,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x75,0x40], ⟨.jcc .ne 64, 2⟩),
   ([0x44,0x89,0xc8], ⟨.mov .d (.reg .rax) (.reg .r9), 3⟩),
   ([0x4a,0x89,0x04,0x1e], ⟨.mov .q (.mem {base := some .rsi, index := some .r11}) (.reg .rax), 4⟩),
   ([0x4a,0x8b,0x44,0x1e,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, index := some .r11, disp := 8}), 5⟩),
   ([0x4a,0x8b,0x4c,0x1e,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, index := some .r11, disp := 16}), 5⟩),
   ([0x48,0x83,0xf9,0xff], ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩),
   ([0x74,0x07], ⟨.jcc .e 7, 2⟩),
   ([0x48,0x89,0x44,0x0e,0x08], ⟨.mov .q (.mem {base := some .rsi, index := some .rcx, disp := 8}) (.reg .rax), 5⟩),
   ([0xeb,0x03], ⟨.jmp (.rel 3), 2⟩),
   ([0x49,0x89,0x00], ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩),
   ([0x74,0x05], ⟨.jcc .e 5, 2⟩),
   ([0x48,0x89,0x4c,0x06,0x10], ⟨.mov .q (.mem {base := some .rsi, index := some .rax, disp := 16}) (.reg .rcx), 5⟩),
   ([0x49,0x39,0xd3], ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩),
   ([0x49,0x0f,0x42,0xd3], ⟨.cmov .b .q .rdx (.reg .r11), 4⟩),
   ([0x4d,0x01,0xd2], ⟨.bin .add .q (.reg .r10) (.reg .r10), 3⟩),
   ([0x49,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩),
   ([0x49,0x83,0xc0,0x08], ⟨.bin .add .q (.reg .r8) (.imm 8), 4⟩),
   ([0xeb,0xac], ⟨.jmp (.rel (-84)), 2⟩),
   ([0x49,0x8b,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r8}), 3⟩),
   ([0x4c,0x89,0x0c,0x16], ⟨.mov .q (.mem {base := some .rsi, index := some .rdx}) (.reg .r9), 4⟩),
   ([0x48,0x89,0x44,0x16,0x08], ⟨.mov .q (.mem {base := some .rsi, index := some .rdx, disp := 8}) (.reg .rax), 5⟩),
   ([0x48,0xc7,0xc1,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .rcx) (.imm (-1)), 7⟩),
   ([0x48,0x89,0x4c,0x16,0x10], ⟨.mov .q (.mem {base := some .rsi, index := some .rdx, disp := 16}) (.reg .rcx), 5⟩),
   ([0x48,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x74,0x05], ⟨.jcc .e 5, 2⟩),
   ([0x48,0x89,0x54,0x06,0x10], ⟨.mov .q (.mem {base := some .rsi, index := some .rax, disp := 16}) (.reg .rdx), 5⟩),
   ([0x49,0x89,0x10], ⟨.mov .q (.mem {base := some .r8}) (.reg .rdx), 3⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 6, 12, 19, 22, 26, 29, 33, 39, 42, 49, 57, 67, 70, 77, 80, 82, 85, 88, 92, 95, 97, 100, 104, 109, 114, 118, 120, 125, 127, 130, 134, 136, 141, 144, 148, 151, 155, 159, 161, 164, 168, 173, 180, 185, 188, 190, 195, 198, 203]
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

end Libp2p.HeapFree.X86_64
