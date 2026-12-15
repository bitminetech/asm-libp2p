import X86.Semantics
import Reference.QuicConfig
import Models.HeapFreeX86_64Contract

namespace Libp2p.QuicConfig.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48,0xc7,0x06,0xc0,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.imm 192), 7⟩),
   ([0x48,0xc7,0x46,0x08,0x01,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 1), 8⟩),
   ([0x48,0x8b,0x47,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48,0x89,0x46,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x48,0x89,0x46,0x18], ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩),
   ([0x48,0x89,0x46,0x20], ⟨.mov .q (.mem {base := some .rsi, disp := 32}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x20], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 32}), 4⟩),
   ([0x48,0x89,0x46,0x28], ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 40}), 4⟩),
   ([0x48,0x89,0x46,0x30], ⟨.mov .q (.mem {base := some .rsi, disp := 48}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x58], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 88}), 4⟩),
   ([0x48,0x89,0x46,0x38], ⟨.mov .q (.mem {base := some .rsi, disp := 56}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x60], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 96}), 4⟩),
   ([0x48,0x89,0x46,0x40], ⟨.mov .q (.mem {base := some .rsi, disp := 64}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x87,0xc8,0x02,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 712}), 7⟩),
   ([0x48,0x89,0x46,0x48], ⟨.mov .q (.mem {base := some .rsi, disp := 72}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x87,0xd0,0x02,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 720}), 7⟩),
   ([0x48,0x89,0x46,0x50], ⟨.mov .q (.mem {base := some .rsi, disp := 80}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x87,0xb8,0x00,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 184}), 7⟩),
   ([0x48,0x89,0x46,0x58], ⟨.mov .q (.mem {base := some .rsi, disp := 88}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x87,0xd8,0x02,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 728}), 7⟩),
   ([0x48,0x89,0x46,0x60], ⟨.mov .q (.mem {base := some .rsi, disp := 96}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x87,0xe0,0x02,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 736}), 7⟩),
   ([0x48,0x89,0x46,0x68], ⟨.mov .q (.mem {base := some .rsi, disp := 104}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x87,0xe8,0x02,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 744}), 7⟩),
   ([0x48,0x89,0x46,0x70], ⟨.mov .q (.mem {base := some .rsi, disp := 112}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x87,0xf0,0x02,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 752}), 7⟩),
   ([0x48,0x89,0x46,0x78], ⟨.mov .q (.mem {base := some .rsi, disp := 120}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x87,0x00,0x03,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 768}), 7⟩),
   ([0x48,0x05,0x00,0x40,0x00,0x00], ⟨.bin .add .q (.reg .rax) (.imm 16384), 6⟩),
   ([0x48,0x89,0x86,0x80,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 128}) (.reg .rax), 7⟩),
   ([0x48,0x8b,0x87,0xc0,0x02,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 704}), 7⟩),
   ([0x48,0xd1,0xe8], ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩),
   ([0x48,0x83,0xe0,0x01], ⟨.bin .and .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48,0x89,0x86,0x88,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 136}) (.reg .rax), 7⟩),
   ([0x48,0x8b,0x87,0xf8,0x02,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 760}), 7⟩),
   ([0x48,0x89,0x86,0x90,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 144}) (.reg .rax), 7⟩),
   ([0x48,0xc7,0x86,0x98,0x00,0x00,0x00,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 152}) (.imm 0), 11⟩),
   ([0x48,0xc7,0x86,0xa0,0x00,0x00,0x00,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 160}) (.imm 0), 11⟩),
   ([0x48,0xc7,0x86,0xa8,0x00,0x00,0x00,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 168}) (.imm 0), 11⟩),
   ([0x48,0xc7,0x86,0xb0,0x00,0x00,0x00,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 176}) (.imm 0), 11⟩),
   ([0x48,0xc7,0x86,0xb8,0x00,0x00,0x00,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsi, disp := 184}) (.imm 0), 11⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 78, 82, 89, 93, 100, 104, 111, 115, 122, 126, 133, 137, 144, 148, 155, 161, 168, 175, 178, 182, 189, 196, 203, 214, 225, 236, 247, 258, 260]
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

end Libp2p.QuicConfig.X86_64
