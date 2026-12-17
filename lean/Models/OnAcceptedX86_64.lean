import X86.Semantics
import Reference.OnAccepted

namespace Libp2p.OnAccepted.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x48,0x8b,0x01], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩),
   ([0x48,0xc7,0x44,0x24,0x20,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩),
   ([0x48,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8,0x7e,0x34,0x00,0x00], ⟨.call (.rel (13438)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x30], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x4c,0x8b,0x42,0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 16}), 4⟩),
   ([0x4d,0x8d,0x48,0x18], ⟨.lea .q .r9 {base := some .r8, disp := 24}, 4⟩),
   ([0x4c,0x8b,0x12], ⟨.mov .q (.reg .r10) (.mem {base := some .rdx}), 3⟩),
   ([0x4d,0x29,0xca], ⟨.bin .sub .q (.reg .r10) (.reg .r9), 3⟩),
   ([0x49,0x01,0xd1], ⟨.bin .add .q (.reg .r9) (.reg .rdx), 3⟩),
   ([0x4c,0x8b,0x5e,0x10], ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x75,0x2a], ⟨.jcc .ne 42, 2⟩),
   ([0x49,0x83,0xfa,0x18], ⟨.bin .cmp .q (.reg .r10) (.imm 24), 4⟩),
   ([0x0f,0x82,0xb0,0x00,0x00,0x00], ⟨.jcc .b 176, 6⟩),
   ([0x49,0xc7,0x01,0x18,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r9}) (.imm 24), 7⟩),
   ([0x49,0xc7,0x41,0x08,0x03,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.imm 3), 8⟩),
   ([0x4d,0x89,0x59,0x10], ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .r11), 4⟩),
   ([0x49,0x83,0xc0,0x18], ⟨.bin .add .q (.reg .r8) (.imm 24), 4⟩),
   ([0x4c,0x89,0x42,0x10], ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .r8), 4⟩),
   ([0xe9,0x90,0x00,0x00,0x00], ⟨.jmp (.rel (144)), 5⟩),
   ([0x48,0x01,0xf9], ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x46,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48,0x89,0x41,0x20], ⟨.mov .q (.mem {base := some .rcx, disp := 32}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x20], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 32}), 4⟩),
   ([0x48,0x89,0x41,0x28], ⟨.mov .q (.mem {base := some .rcx, disp := 40}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 40}), 4⟩),
   ([0x48,0x89,0x41,0x30], ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x30], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 48}), 4⟩),
   ([0x48,0x89,0x41,0x38], ⟨.mov .q (.mem {base := some .rcx, disp := 56}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x31], ⟨.mov .q (.reg .rsi) (.mem {base := some .rcx}), 3⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x02,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 8589934592), 10⟩),
   ([0x48,0x01,0xf0], ⟨.bin .add .q (.reg .rax) (.reg .rsi), 3⟩),
   ([0x48,0x89,0x01], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩),
   ([0x49,0x83,0xfa,0x20], ⟨.bin .cmp .q (.reg .r10) (.imm 32), 4⟩),
   ([0x72,0x4a], ⟨.jcc .b 74, 2⟩),
   ([0x48,0x8b,0x4c,0x24,0x30], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48,0x2b,0x8f,0x10,0x05,0x00,0x00], ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rdi, disp := 1296}), 7⟩),
   ([0x48,0xb8,0xb2,0x1f,0xfb,0xb1,0x01,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.imm 7280992178), 10⟩),
   ([0x48,0x0f,0xaf,0xc8], ⟨.imulr .q .rcx (.reg .rax) none, 4⟩),
   ([0x48,0xc1,0xe1,0x1b], ⟨.shift .shl .q (.reg .rcx) (.imm8 27), 4⟩),
   ([0x48,0xc1,0xe9,0x20], ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩),
   ([0x48,0xc1,0xe6,0x20], ⟨.shift .shl .q (.reg .rsi) (.imm8 32), 4⟩),
   ([0x48,0x09,0xf1], ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩),
   ([0x49,0xc7,0x01,0x20,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r9}) (.imm 32), 7⟩),
   ([0x49,0xc7,0x41,0x08,0x02,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.imm 2), 8⟩),
   ([0x4d,0x89,0x59,0x10], ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .r11), 4⟩),
   ([0x49,0x89,0x49,0x18], ⟨.mov .q (.mem {base := some .r9, disp := 24}) (.reg .rcx), 4⟩),
   ([0x49,0x83,0xc0,0x20], ⟨.bin .add .q (.reg .r8) (.imm 32), 4⟩),
   ([0x4c,0x89,0x42,0x10], ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .r8), 4⟩),
   ([0xeb,0x0a], ⟨.jmp (.rel (10)), 2⟩),
   ([0x48,0x8d,0x74,0x24,0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8,0x27,0x0b,0xff,0xff], ⟨.call (.rel (-62681)), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 21, 30, 35, 40, 45, 50, 54, 59, 64, 69, 73, 77, 80, 83, 86, 90, 93, 95, 99, 105, 112, 120, 124, 128, 132, 137, 140, 144, 148, 152, 156, 160, 164, 168, 172, 175, 185, 188, 191, 195, 197, 202, 209, 219, 223, 227, 231, 235, 238, 245, 253, 257, 261, 265, 269, 271, 276, 281, 283, 287]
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

end Libp2p.OnAccepted.X86_64
