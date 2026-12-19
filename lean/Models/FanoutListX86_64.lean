import X86.Semantics
import Reference.FanoutList
import Models.HeapFreeX86_64Contract

namespace Libp2p.FanoutList.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x58], ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩),
   ([0x48,0x89,0x3c,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   ([0x48,0x89,0x74,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩),
   ([0x48,0x89,0x4c,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩),
   ([0x4c,0x89,0x44,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r8), 5⟩),
   ([0x4c,0x89,0x4c,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r9), 5⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x89,0x44,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x42,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 16}), 4⟩),
   ([0x48,0x89,0x44,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x42,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 40}), 4⟩),
   ([0x49,0x89,0x80,0x30,0x01,0x00,0x00], ⟨.mov .q (.mem {base := some .r8, disp := 304}) (.reg .rax), 7⟩),
   ([0x49,0x8b,0x80,0x28,0x01,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 296}), 7⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x85,0x8e,0x00,0x00,0x00], ⟨.jcc .ne (142), 6⟩),
   ([0x48,0xc7,0x42,0x10,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.imm 0), 8⟩),
   ([0xe8,0xf6,0xf0,0xff,0xff], ⟨.call (.rel (-3850)), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x10], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x18], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0xc7,0x44,0x24,0x40,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 0), 9⟩),
   ([0x48,0x89,0x44,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0x48,0x8b,0x54,0x24,0x28], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0xe8,0x3c,0xf9,0xfe,0xff], ⟨.call (.rel (-67268)), 5⟩),
   ([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x20], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x4c,0x8b,0x4c,0x24,0x38], ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x48], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x4c,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x73,0x03], ⟨.jcc .ae (3), 2⟩),
   ([0x49,0x89,0xc1], ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩),
   ([0x4d,0x89,0x88,0x28,0x01,0x00,0x00], ⟨.mov .q (.mem {base := some .r8, disp := 296}) (.reg .r9), 7⟩),
   ([0x4c,0x8b,0x42,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 8}), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x4c,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x73,0x1b], ⟨.jcc .ae (27), 2⟩),
   ([0x44,0x8b,0x14,0x81], ⟨.mov .d (.reg .r10) (.mem {base := some .rcx, index := some .rax, scale := .s4}), 4⟩),
   ([0x4d,0x0f,0xaf,0xd0], ⟨.imulr .q .r10 (.reg .r8) none, 4⟩),
   ([0x49,0x01,0xf2], ⟨.bin .add .q (.reg .r10) (.reg .rsi), 3⟩),
   ([0x4d,0x8b,0x1a], ⟨.mov .q (.reg .r11) (.mem {base := some .r10}), 3⟩),
   ([0x49,0x83,0xcb,0x04], ⟨.bin .or .q (.reg .r11) (.imm 4), 4⟩),
   ([0x4d,0x89,0x1a], ⟨.mov .q (.mem {base := some .r10}) (.reg .r11), 3⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩),
   ([0xeb,0xe0], ⟨.jmp (.rel (-32)), 2⟩),
   ([0x48,0x8b,0x44,0x24,0x30], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x48,0xc7,0x42,0x10,0x04,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.imm 4), 8⟩),
   ([0x48,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0xf0,0xff], ⟨.mov .q (.reg .rax) (.imm 18442240474082181120), 10⟩),
   ([0x48,0x89,0x42,0x20], ⟨.mov .q (.mem {base := some .rdx, disp := 32}) (.reg .rax), 4⟩),
   ([0xe8,0x52,0xf0,0xff,0xff], ⟨.call (.rel (-4014)), 5⟩),
   ([0x48,0x83,0xc4,0x58], ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 13, 18, 23, 28, 33, 36, 41, 45, 50, 54, 61, 68, 71, 77, 85, 90, 95, 100, 103, 112, 117, 122, 127, 132, 136, 141, 146, 151, 156, 161, 166, 169, 171, 174, 181, 185, 187, 190, 192, 196, 200, 203, 206, 210, 213, 217, 219, 224, 227, 235, 245, 249, 254, 258]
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

end Libp2p.FanoutList.X86_64
