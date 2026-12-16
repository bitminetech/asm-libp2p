import X86.Semantics
import Reference.McShift

namespace Libp2p.McShift.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x87,0x10,0x06,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1552}), 7⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x7a], ⟨.jcc .e 122, 2⟩),
   ([0x4c,0x8b,0x87,0x08,0x06,0x00,0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1544}), 7⟩),
   ([0x4c,0x8b,0x8f,0x78,0x05,0x00,0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1400}), 7⟩),
   ([0x49,0x29,0xc0], ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x4c,0x89,0xc0], ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x48,0xc1,0xf8,0x3f], ⟨.shift .sar .q (.reg .rax) (.imm8 63), 4⟩),
   ([0x4c,0x21,0xc8], ⟨.bin .and .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x49,0x01,0xc0], ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x48,0x8b,0x8f,0x88,0x05,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 1416}), 7⟩),
   ([0x4c,0x89,0xc2], ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩),
   ([0x48,0x0f,0xaf,0xd1], ⟨.imulr .q .rdx (.reg .rcx) none, 4⟩),
   ([0x48,0x03,0x97,0x70,0x05,0x00,0x00], ⟨.bin .add .q (.reg .rdx) (.mem {base := some .rdi, disp := 1392}), 7⟩),
   ([0x48,0x8d,0x34,0x17], ⟨.lea .q .rsi {base := some .rdi, index := some .rdx}, 4⟩),
   ([0x48,0x8b,0x46,0x40], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 64}), 4⟩),
   ([0x48,0x03,0x87,0x28,0x03,0x00,0x00], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 808}), 7⟩),
   ([0x48,0x3b,0x87,0x20,0x06,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := 1568}), 7⟩),
   ([0x77,0x2f], ⟨.jcc .a 47, 2⟩),
   ([0x48,0x8b,0x46,0x30], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 48}), 4⟩),
   ([0x4d,0x01,0xc9], ⟨.bin .add .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x48,0x89,0x44,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩),
   ([0x4c,0x89,0x4c,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r9), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩),
   ([0x48,0x89,0x54,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x08], ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩),
   ([0xe8,0x73,0x42,0xff,0xff], ⟨.call (.rel (-48525)), 5⟩),
   ([0xe9,0x76,0xff,0xff,0xff], ⟨.jmp (.rel (-138)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 12, 19, 22, 24, 31, 38, 41, 44, 48, 51, 54, 61, 64, 68, 75, 79, 83, 90, 97, 99, 103, 106, 111, 116, 121, 126, 131, 136, 141, 146, 148, 152]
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

end Libp2p.McShift.X86_64
