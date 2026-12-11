import X86.Semantics
import Reference.Params

namespace Libp2p.Params.X86_64

open X86


def sites : List (List UInt8 × Instr) :=
  [([0x48, 0x69, 0x06, 0xc8, 0x01, 0x00, 0x00], ⟨.imulr .q .rax (.mem {base := some .rsi}) (some 456), 7⟩),
   ([0x48, 0x03, 0x87, 0x40, 0x05, 0x00, 0x00], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1344}), 7⟩),
   ([0x48, 0x8d, 0x34, 0x07], ⟨.lea .q .rsi {base := some .rdi, index := some .rax}, 4⟩),
   ([0x48, 0x05, 0x40, 0x01, 0x00, 0x00], ⟨.bin .add .q (.reg .rax) (.imm 320), 6⟩),
   ([0x31, 0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x48, 0x83, 0x3e, 0x00], ⟨.bin .cmp .q (.mem {base := some .rsi}) (.imm 0), 4⟩),
   ([0x48, 0x0f, 0x44, 0xc1], ⟨.cmov .e .q .rax (.reg .rcx), 4⟩),
   ([0x48, 0xf7, 0x46, 0x08, 0x02, 0x00, 0x00, 0x00], ⟨.bin .test .q (.mem {base := some .rsi, disp := 8}) (.imm 2), 8⟩),
   ([0x48, 0x0f, 0x44, 0xc1], ⟨.cmov .e .q .rax (.reg .rcx), 4⟩),
   ([0x48, 0x83, 0xbf, 0x98, 0x03, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 920}) (.imm 0), 8⟩),
   ([0x48, 0x0f, 0x44, 0xc1], ⟨.cmov .e .q .rax (.reg .rcx), 4⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 7, 14, 18, 24, 26, 30, 34, 42, 46, 54, 58, 61, 63]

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

end Libp2p.Params.X86_64
