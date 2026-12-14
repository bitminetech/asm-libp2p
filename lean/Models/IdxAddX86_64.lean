import X86.Semantics
import Reference.IdxAdd

namespace Libp2p.IdxAdd.X86_64

open X86


def backDelta : Val := -29#64

def moreDelta : Val := -14#64

def wrapDelta : Val := -18#64

def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x46,16], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x8b,0x46,8], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x8b,0x36], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   ([0xb9,64,0,0,0], ⟨.mov .d (.reg .rcx) (.imm 64), 5⟩),
   ([0x49,0x89,0xc1], ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩),
   ([0x49,0xc1,0xe9,63], ⟨.shift .shr .q (.reg .r9) (.imm8 63), 4⟩),
   ([0x48,1,0xc0], ⟨.bin .add .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x49,0x8d,0x14,0x51], ⟨.lea .q .rdx {base := some .r9, index := some .rdx, scale := .s2}, 4⟩),
   ([0x49,0x89,0xd1], ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩),
   ([0x49,0x29,0xf1], ⟨.bin .sub .q (.reg .r9) (.reg .rsi), 3⟩),
   ([0x49,0x0f,0x43,0xd1], ⟨.cmov .ae .q .rdx (.reg .r9), 4⟩),
   ([0x48,0xff,0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   ([0x75,0xe3], ⟨.jcc .ne backDelta, 2⟩),
   ([0x41,0xff,0xc0], ⟨.un .inc .d (.reg .r8), 3⟩),
   ([0x83,0x3c,0x97,0], ⟨.bin .cmp .d (.mem {base := some .rdi, index := some .rdx, scale := .s4}) (.imm 0), 4⟩),
   ([0x74,12], ⟨.jcc .e 12, 2⟩),
   ([0x48,0xff,0xc2], ⟨.un .inc .q (.reg .rdx), 3⟩),
   ([0x48,0x39,0xf2], ⟨.bin .cmp .q (.reg .rdx) (.reg .rsi), 3⟩),
   ([0x72,0xf2], ⟨.jcc .b moreDelta, 2⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   ([0xeb,0xee], ⟨.jmp (.rel wrapDelta), 2⟩),
   ([0x44,0x89,4,0x97], ⟨.mov .d (.mem {base := some .rdi, index := some .rdx, scale := .s4}) (.reg .r8), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 11, 13, 18, 21, 25, 28, 32, 35, 38, 42, 45, 47, 50, 54, 56, 59, 62, 64, 66, 68, 72, 74]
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

end Libp2p.IdxAdd.X86_64
