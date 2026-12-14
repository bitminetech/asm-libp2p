import X86.Semantics
import Reference.MuxFind

namespace Libp2p.MuxFind.X86_64

open X86


def backDelta : Val := -47#64

def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x97,0x20,0x05,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 1312}), 7⟩),
   ([0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x8b,0x46,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x4c,0x8b,0x4e,0x10], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x83,0xf9,0xff], ⟨.bin .cmp .q (.reg .rcx) (.imm sentinel), 4⟩),
   ([0x74,0x29], ⟨.jcc .e 41, 2⟩),
   ([0x48,0x69,0xc1,0x70,0x01,0x00,0x00], ⟨.imulr .q .rax (.reg .rcx) (some 368), 7⟩),
   ([0x4c,0x01,0xd0], ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x4c,0x8b,0x5c,0x07,0x10], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, index := some .rax, disp := 16}), 5⟩),
   ([0x4d,0x39,0xc3], ⟨.bin .cmp .q (.reg .r11) (.reg .r8), 3⟩),
   ([0x75,0x0e], ⟨.jcc .ne 14, 2⟩),
   ([0x4c,0x8b,0x5c,0x07,0x18], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, index := some .rax, disp := 24}), 5⟩),
   ([0x49,0x83,0xe3,0x01], ⟨.bin .and .q (.reg .r11) (.imm 1), 4⟩),
   ([0x4d,0x39,0xcb], ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩),
   ([0x74,0x0c], ⟨.jcc .e 12, 2⟩),
   ([0x48,0x8b,0x4c,0x07,0x70], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, index := some .rax, disp := 112}), 5⟩),
   ([0xeb,0xd1], ⟨.jmp (.rel backDelta), 2⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0x48,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 10, 14, 18, 22, 24, 31, 34, 39, 42, 44, 49, 53, 56, 58, 63, 65, 70, 73, 75]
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

end Libp2p.MuxFind.X86_64
