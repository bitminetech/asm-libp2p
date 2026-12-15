import X86.Semantics
import Reference.PeerEvict
import Models.PeerReleaseX86_64Contract

namespace Libp2p.PeerEvict.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
   ([0x4c,0x8b,0x47,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x41,0xb9,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .r9) (.imm 0), 6⟩),
   ([0x49,0xc7,0xc2,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r10) (.imm (-1)), 7⟩),
   ([0x49,0x83,0xf8,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩),
   ([0x74,0x2a], ⟨.jcc .e 42, 2⟩),
   ([0x49,0x83,0xe8,0x01], ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩),
   ([0x4d,0x69,0xd8,0xb8,0x00,0x00,0x00], ⟨.imulr .q .r11 (.reg .r8) (some 184), 7⟩),
   ([0x49,0x01,0xd3], ⟨.bin .add .q (.reg .r11) (.reg .rdx), 3⟩),
   ([0x41,0x83,0x7b,0x04,0x02], ⟨.bin .cmp .d (.mem {base := some .r11, disp := 4}) (.imm 2), 5⟩),
   ([0x75,0xe5], ⟨.jcc .ne (-27), 2⟩),
   ([0x49,0x8b,0x83,0x98,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 152}), 7⟩),
   ([0x4c,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x77,0xd9], ⟨.jcc .a (-39), 2⟩),
   ([0x49,0x89,0xc2], ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩),
   ([0x4d,0x8d,0x48,0x01], ⟨.lea .q .r9 {base := some .r8, disp := 1}, 4⟩),
   ([0xeb,0xd0], ⟨.jmp (.rel (-48)), 2⟩),
   ([0x4c,0x89,0x09], ⟨.mov .q (.mem {base := some .rcx}) (.reg .r9), 3⟩),
   ([0x49,0x83,0xf9,0x00], ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩),
   ([0x74,0x1b], ⟨.jcc .e 27, 2⟩),
   ([0x49,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .r9) (.imm 1), 4⟩),
   ([0x49,0x69,0xc1,0xb8,0x00,0x00,0x00], ⟨.imulr .q .rax (.reg .r9) (some 184), 7⟩),
   ([0x48,0x01,0xc2], ⟨.bin .add .q (.reg .rdx) (.reg .rax), 3⟩),
   ([0x4c,0x0f,0xaf,0x0f], ⟨.imulr .q .r9 (.mem {base := some .rdi}) none, 4⟩),
   ([0x4a,0x8d,0x34,0xce], ⟨.lea .q .rsi {base := some .rsi, index := some .r9, scale := .s8}, 4⟩),
   ([0xe8,0x57,0x00,0x00,0x00], ⟨.call (.rel 87), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 14, 21, 25, 27, 31, 38, 41, 46, 48, 55, 58, 60, 63, 67, 69, 72, 76, 78, 82, 89, 92, 96, 100, 105, 107, 111]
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

end Libp2p.PeerEvict.X86_64
