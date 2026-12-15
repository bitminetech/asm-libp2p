import X86.Semantics
import Reference.PromiseAdd

namespace Libp2p.PromiseAdd.X86_64

open X86


def backDelta : Val := -24#64

def sites : List (List UInt8 × Instr) :=
  [([0xb9,0x00,0x04,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 1024), 5⟩),
   ([0x49,0xc7,0xc0,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r8) (.imm (-1)), 7⟩),
   ([0x48,0x83,0xf9,0x00], ⟨.bin .cmp .q (.reg .rcx) (.imm 0), 4⟩),
   ([0x74,0x4f], ⟨.jcc .e 79, 2⟩),
   ([0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x4c,0x39,0xc0], ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x74,0x0a], ⟨.jcc .e 10, 2⟩),
   ([0x48,0x83,0xc6,0x38], ⟨.bin .add .q (.reg .rsi) (.imm 56), 4⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩),
   ([0xeb,0xe8], ⟨.jmp (.rel backDelta), 2⟩),
   ([0x48,0x8b,0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0}), 3⟩),
   ([0x48,0x89,0x06], ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .rax), 3⟩),
   ([0x48,0x8b,0x47,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x4c,0x8b,0x4f,0x38], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 56}), 4⟩),
   ([0x4c,0x01,0xc8], ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x48,0x89,0x46,0x08], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x48,0x89,0x46,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩),
   ([0x48,0x89,0x46,0x18], ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x20], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 32}), 4⟩),
   ([0x48,0x89,0x46,0x20], ⟨.mov .q (.mem {base := some .rsi, disp := 32}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 40}), 4⟩),
   ([0x48,0x89,0x46,0x28], ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x47,0x30], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩),
   ([0x48,0x89,0x46,0x30], ⟨.mov .q (.mem {base := some .rsi, disp := 48}) (.reg .rax), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 5, 12, 16, 18, 21, 24, 26, 30, 34, 36, 39, 42, 46, 50, 53, 57, 61, 65, 69, 73, 77, 81, 85, 89, 93, 97, 99]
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

end Libp2p.PromiseAdd.X86_64
