import X86.Semantics

namespace Libp2p.ShellLayout.X86_64

open X86


/-- Exact byte sequences of the core ABI leaf linked on Linux, macOS and Windows. -/
def sites : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x0f], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩),
   ([0x4c,0x8b,0x47,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74,0x5d], ⟨.jcc .e 93, 2⟩),
   ([0x48,0x81,0xf9,0x00,0x00,0x01,0x00], ⟨.bin .cmp .q (.reg .rcx) (.imm 65536), 7⟩),
   ([0x77,0x54], ⟨.jcc .a 84, 2⟩),
   ([0x49,0x81,0xf8,0x00,0x10,0x00,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 4096), 7⟩),
   ([0x72,0x4b], ⟨.jcc .b 75, 2⟩),
   ([0x49,0x81,0xf8,0x00,0x00,0x00,0x40], ⟨.bin .cmp .q (.reg .r8) (.imm 1073741824), 7⟩),
   ([0x77,0x42], ⟨.jcc .a 66, 2⟩),
   ([0x49,0x83,0xc0,0x07], ⟨.bin .add .q (.reg .r8) (.imm 7), 4⟩),
   ([0x49,0x83,0xe0,0xf8], ⟨.bin .and .q (.reg .r8) (.imm 0xfffffffffffffff8), 4⟩),
   ([0x4d,0x8d,0x48,0x20], ⟨.lea .q .r9 {base := some .r8, disp := 32}, 4⟩),
   ([0x49,0xc7,0xc2,0x08,0x01,0x00,0x00], ⟨.mov .q (.reg .r10) (.imm 264), 7⟩),
   ([0x4c,0x8d,0x59,0x18], ⟨.lea .q .r11 {base := some .rcx, disp := 24}, 4⟩),
   ([0x4d,0x6b,0xdb,0x10], ⟨.imulr .q .r11 (.reg .r11) (some 16), 4⟩),
   ([0x4d,0x01,0xd3], ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩),
   ([0x48,0x89,0xc8], ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x49,0x0f,0xaf,0xc1], ⟨.imulr .q .rax (.reg .r9) none, 4⟩),
   ([0x4c,0x01,0xd8], ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x48,0x89,0x06], ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩),
   ([0x48,0x89,0x4e,0x08], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rcx), 4⟩),
   ([0x4c,0x89,0x46,0x10], ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .r8), 4⟩),
   ([0x4c,0x89,0x4e,0x18], ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .r9), 4⟩),
   ([0x4c,0x89,0x56,0x20], ⟨.mov .q (.mem {base := some .rsi, disp := 32}) (.reg .r10), 4⟩),
   ([0x4c,0x89,0x5e,0x28], ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .r11), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8,0x02,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat :=
  [0,3,7,10,12,19,21,28,30,37,39,43,47,51,58,62,66,69,72,76,79,82,86,90,94,98,102,104,105,110]

def instructions : List Instr := sites.map Prod.snd

/-- Match only complete encodings in this program's scoped decode table. -/
def decode (bytes : List UInt8) : Option Instr :=
  (sites.find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem encoded_extents :
    (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
      offsets.drop 1 ++ [image.length] := by decide +kernel

theorem fetch_site (base : Val) (s : Cpu) (i : Nat) (endImage : i < offsets.length)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offsets[i]) :
    fetch base s = some instructions[i]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : offsets[i] ∈ offsets := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = offsets[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) image_decode
  have fit : i < instructions.length := endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded

end Libp2p.ShellLayout.X86_64
