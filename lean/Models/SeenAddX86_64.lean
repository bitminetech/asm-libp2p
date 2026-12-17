import X86.Semantics
import Reference.SeenAdd

namespace Libp2p.SeenAdd.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x28], ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x48,0x8b,0x87,0x00,0x06,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1536}), 7⟩),
   ([0x48,0x3b,0x87,0x60,0x05,0x00,0x00], ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := 1376}), 7⟩),
   ([0x72,0x1d], ⟨.jcc .b 29, 2⟩),
   ([0x48,0x8d,0x8f,0x00,0x06,0x00,0x00], ⟨.lea .q .rcx {base := some .rdi, disp := 1536}, 7⟩),
   ([0x48,0x8b,0x97,0x58,0x05,0x00,0x00], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 1368}), 7⟩),
   ([0x48,0x01,0xfa], ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩),
   ([0x48,0x03,0x3e], ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x83,0xc6,0x20], ⟨.bin .add .q (.reg .rsi) (.imm 32), 4⟩),
   ([0xe8,0x91,0xc0,0x00,0x00], ⟨.call (.rel (49297)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x03,0x3e], ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x83,0xc6,0x08], ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩),
   ([0xe8,0x3c,0xfd,0xff,0xff], ⟨.call (.rel (-708)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x4e,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x48,0x89,0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩),
   ([0x4c,0x6b,0xc1,0x60], ⟨.imulr .q .r8 (.reg .rcx) (some 96), 4⟩),
   ([0x4c,0x03,0x87,0x58,0x05,0x00,0x00], ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, disp := 1368}), 7⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x48,0x8b,0x46,0x38], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 56}), 4⟩),
   ([0x49,0x89,0x00], ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩),
   ([0x48,0x8b,0x46,0x40], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 64}), 4⟩),
   ([0x49,0x89,0x40,0x08], ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x48], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 72}), 4⟩),
   ([0x49,0x89,0x40,0x10], ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x50], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 80}), 4⟩),
   ([0x49,0x89,0x40,0x18], ⟨.mov .q (.mem {base := some .r8, disp := 24}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x58], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 88}), 4⟩),
   ([0x49,0x89,0x40,0x20], ⟨.mov .q (.mem {base := some .r8, disp := 32}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x60], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 96}), 4⟩),
   ([0x49,0x89,0x40,0x28], ⟨.mov .q (.mem {base := some .r8, disp := 40}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x68], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 104}), 4⟩),
   ([0x49,0x89,0x40,0x30], ⟨.mov .q (.mem {base := some .r8, disp := 48}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x46,0x70], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 112}), 4⟩),
   ([0x49,0x89,0x40,0x40], ⟨.mov .q (.mem {base := some .r8, disp := 64}) (.reg .rax), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x49,0x89,0x40,0x38], ⟨.mov .q (.mem {base := some .r8, disp := 56}) (.reg .rax), 4⟩),
   ([0x49,0x89,0x40,0x48], ⟨.mov .q (.mem {base := some .r8, disp := 72}) (.reg .rax), 4⟩),
   ([0x49,0x89,0x40,0x50], ⟨.mov .q (.mem {base := some .r8, disp := 80}) (.reg .rax), 4⟩),
   ([0x49,0x89,0x40,0x58], ⟨.mov .q (.mem {base := some .r8, disp := 88}) (.reg .rax), 4⟩),
   ([0x48,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x48,0x3b,0x8f,0x60,0x05,0x00,0x00], ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rdi, disp := 1376}), 7⟩),
   ([0x72,0x02], ⟨.jcc .b 2, 2⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48,0x89,0x8f,0xf8,0x05,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 1528}) (.reg .rcx), 7⟩),
   ([0x48,0x8b,0x87,0x00,0x06,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1536}), 7⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48,0x89,0x87,0x00,0x06,0x00,0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 1536}) (.reg .rax), 7⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x28], ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 25, 32, 34, 41, 48, 51, 54, 58, 63, 67, 72, 75, 79, 84, 88, 93, 98, 102, 105, 109, 116, 119, 123, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182, 184, 188, 192, 196, 200, 204, 211, 213, 215, 222, 229, 233, 240, 242, 246]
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

end Libp2p.SeenAdd.X86_64
