import X86.Semantics
import Reference.StreamQueue
import Models.HeapFreeX86_64Contract

namespace Libp2p.StreamQueue.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x48,0x8b,0x46,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x76], ⟨.jcc .e (118), 2⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx), 5⟩),
   ([0xe8,0xcf,0xfe,0xff,0xff], ⟨.call (.rel (-305)), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x20], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x28], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x30], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x4c,0x8b,0x06], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x74,0x52], ⟨.jcc .e (82), 2⟩),
   ([0x4c,0x8b,0x4e,0x10], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x49,0x01,0xf9], ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩),
   ([0x4c,0x8b,0x56,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x4d,0x8b,0x59,0x60], ⟨.mov .q (.reg .r11) (.mem {base := some .r9, disp := 96}), 4⟩),
   ([0x49,0x8b,0x41,0x68], ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 104}), 4⟩),
   ([0x49,0x83,0xfb,0xff], ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩),
   ([0x75,0x06], ⟨.jcc .ne (6), 2⟩),
   ([0x4d,0x89,0x41,0x58], ⟨.mov .q (.mem {base := some .r9, disp := 88}) (.reg .r8), 4⟩),
   ([0xeb,0x06], ⟨.jmp (.rel (6)), 2⟩),
   ([0x49,0x01,0xfb], ⟨.bin .add .q (.reg .r11) (.reg .rdi), 3⟩),
   ([0x4d,0x89,0x03], ⟨.mov .q (.mem {base := some .r11}) (.reg .r8), 3⟩),
   ([0x4d,0x89,0x41,0x60], ⟨.mov .q (.mem {base := some .r9, disp := 96}) (.reg .r8), 4⟩),
   ([0x4c,0x01,0xd0], ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x49,0x89,0x41,0x68], ⟨.mov .q (.mem {base := some .r9, disp := 104}) (.reg .rax), 4⟩),
   ([0x49,0x01,0xf8], ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0x49,0x83,0xc0,0x18], ⟨.bin .add .q (.reg .r8) (.imm 24), 4⟩),
   ([0x0f,0xb6,0x02], ⟨.movx .zero .d .b .rax (.mem {base := some .rdx}), 3⟩),
   ([0x41,0x88,0x00], ⟨.mov .b (.mem {base := some .r8}) (.reg .rax), 3⟩),
   ([0x48,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x49,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩),
   ([0x49,0x83,0xea,0x01], ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩),
   ([0x75,0xec], ⟨.jcc .ne (-20), 2⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0xeb,0x05], ⟨.jmp (.rel (5)), 2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x48,0x83,0xc4,0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 11, 13, 18, 23, 28, 33, 38, 43, 48, 51, 54, 56, 60, 63, 67, 71, 75, 79, 81, 85, 87, 90, 93, 97, 100, 104, 107, 111, 114, 117, 121, 125, 129, 131, 136, 138, 143, 147]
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

end Libp2p.StreamQueue.X86_64
