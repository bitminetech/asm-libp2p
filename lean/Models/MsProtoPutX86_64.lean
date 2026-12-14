import X86.Semantics
import Reference.MsProtoPut

namespace Libp2p.MsProtoPut.X86_64

open X86


def backDelta : Val := -20#64

def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x0f], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩),
   ([0x4c,0x8b,0x47,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x4c,0x01,0xc6], ⟨.bin .add .q (.reg .rsi) (.reg .r8), 3⟩),
   ([0x4c,0x8d,0x41,0x01], ⟨.lea .q .r8 {base := some .rcx, disp := 1}, 4⟩),
   ([0x44,0x88,0x42,0x08], ⟨.mov .b (.mem {base := some .rdx, disp := 8}) (.reg .r8), 4⟩),
   ([0x49,0x89,0xd1], ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩),
   ([0x49,0x83,0xc1,0x09], ⟨.bin .add .q (.reg .r9) (.imm 9), 4⟩),
   ([0x49,0x81,0xf8,0x80,0x00,0x00,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩),
   ([0x72,0x10], ⟨.jcc .b 16, 2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x41,0x88,0x01], ⟨.mov .b (.mem {base := some .r9}) (.reg .rax), 3⟩),
   ([0x49,0x83,0xc1,0x01], ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩),
   ([0x49,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩),
   ([0x49,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩),
   ([0x4c,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩),
   ([0xb8,0x00,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 0), 5⟩),
   ([0x48,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x74,0x0f], ⟨.jcc .e 15, 2⟩),
   ([0x4c,0x0f,0xb6,0x04,0x06], ⟨.movx .zero .q .b .r8 (.mem {base := some .rsi, index := some .rax}), 5⟩),
   ([0x45,0x88,0x04,0x01], ⟨.mov .b (.mem {base := some .r9, index := some .rax}) (.reg .r8), 4⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩),
   ([0xeb,0xec], ⟨.jmp (.rel backDelta), 2⟩),
   ([0x41,0xc6,0x04,0x01,0x0a], ⟨.mov .b (.mem {base := some .r9, index := some .rax}) (.imm 10), 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 3, 7, 10, 14, 18, 21, 25, 32, 34, 39, 42, 46, 50, 54, 57, 62, 65, 67, 72, 76, 80, 82, 87, 89]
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

end Libp2p.MsProtoPut.X86_64
