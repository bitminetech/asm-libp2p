import X86.Semantics
import Reference.PeerTopic

namespace Libp2p.PeerTopic.X86_64

open X86


def backDelta : Val := -20#64

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x4e,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x89,0xc8], ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x48,0x83,0xc0,0x2f], ⟨.bin .add .q (.reg .rax) (.imm 47), 4⟩),
   ([0x48,0x83,0xe0,0xf8], ⟨.bin .and .q (.reg .rax) (.imm 0xfffffffffffffff8), 4⟩),
   ([0x4c,0x8b,0x4f,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x4c,0x8b,0x57,0x10], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x4d,0x01,0xd1], ⟨.bin .add .q (.reg .r9) (.reg .r10), 3⟩),
   ([0x4c,0x8b,0x1f], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi}), 3⟩),
   ([0x4d,0x29,0xcb], ⟨.bin .sub .q (.reg .r11) (.reg .r9), 3⟩),
   ([0x49,0x39,0xc3], ⟨.bin .cmp .q (.reg .r11) (.reg .rax), 3⟩),
   ([0x72,0x55], ⟨.jcc .b 85, 2⟩),
   ([0x49,0x01,0xf9], ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩),
   ([0x4c,0x8b,0x02], ⟨.mov .q (.reg .r8) (.mem {base := some .rdx}), 3⟩),
   ([0x4c,0x8b,0x5a,0x08], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 8}), 4⟩),
   ([0x49,0x01,0xc2], ⟨.bin .add .q (.reg .r10) (.reg .rax), 3⟩),
   ([0x4c,0x89,0x57,0x10], ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .r10), 4⟩),
   ([0x49,0x89,0x01], ⟨.mov .q (.mem {base := some .r9}) (.reg .rax), 3⟩),
   ([0x41,0xba,0x13,0x00,0x00,0x00], ⟨.mov .d (.reg .r10) (.imm 19), 6⟩),
   ([0x4d,0x89,0x51,0x08], ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.reg .r10), 4⟩),
   ([0x4d,0x89,0x41,0x10], ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .r8), 4⟩),
   ([0x4d,0x89,0x59,0x18], ⟨.mov .q (.mem {base := some .r9, disp := 24}) (.reg .r11), 4⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   ([0x49,0x89,0x54,0x01,0xf8], ⟨.mov .q (.mem {base := some .r9, index := some .rax, disp := -8}) (.reg .rdx), 5⟩),
   ([0x49,0x89,0x49,0x20], ⟨.mov .q (.mem {base := some .r9, disp := 32}) (.reg .rcx), 4⟩),
   ([0x48,0x83,0xc6,0x20], ⟨.bin .add .q (.reg .rsi) (.imm 32), 4⟩),
   ([0x49,0x83,0xc1,0x28], ⟨.bin .add .q (.reg .r9) (.imm 40), 4⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0x48,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x74,0x0f], ⟨.jcc .e 15, 2⟩),
   ([0x4c,0x0f,0xb6,0x04,0x06], ⟨.movx .zero .q .b .r8 (.mem {base := some .rsi, index := some .rax}), 5⟩),
   ([0x45,0x88,0x04,0x01], ⟨.mov .b (.mem {base := some .r9, index := some .rax}) (.reg .r8), 4⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩),
   ([0xeb,0xec], ⟨.jmp (.rel backDelta), 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 7, 11, 15, 19, 23, 26, 29, 32, 35, 37, 40, 43, 47, 50, 54, 57, 63, 67, 71, 75, 77, 82, 86, 90, 94, 99, 102, 104, 109, 113, 117, 119, 121, 122, 127]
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

end Libp2p.PeerTopic.X86_64
