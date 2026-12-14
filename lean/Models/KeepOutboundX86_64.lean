import X86.Semantics

namespace Libp2p.KeepOutbound.X86_64

open X86

def outboundBase (base : Val) : Val := base - 1312

def sites : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx), 1⟩),
   ([0x55], ⟨.push .q (.reg .rbp), 1⟩),
   ([0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩),
   ([0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩),
   ([0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩),
   ([0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩),
   ([0x48, 0x83, 0xec, 0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x48, 0x89, 0xfb], ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩),
   ([0x48, 0x89, 0x54, 0x24, 0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩),
   ([0x48, 0x8b, 0x2e], ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩),
   ([0x4c, 0x8b, 0x66, 0x08], ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48, 0x8b, 0x46, 0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48, 0x89, 0x44, 0x24, 0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩),
   ([0x4c, 0x39, 0xe5], ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩),
   ([0x49, 0x0f, 0x43, 0xec], ⟨.cmov .ae .q .rbp (.reg .r12), 4⟩),
   ([0x45, 0x31, 0xed], ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩),
   ([0x48, 0xc7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩),
   ([0x48, 0x8b, 0x34, 0x24], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩),
   ([0x48, 0x39, 0xee], ⟨.bin .cmp .q (.reg .rsi) (.reg .rbp), 3⟩),
   ([0x73, 0x2a], ⟨.jcc .ae 42, 2⟩),
   ([0x48, 0x89, 0x74, 0x24, 0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩),
   ([0x48, 0x89, 0xdf], ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩),
   ([0x48, 0x8d, 0x74, 0x24, 0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48, 0x8b, 0x54, 0x24, 0x18], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48, 0x8d, 0x4c, 0x24, 0x28], ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩),
   ([0xe8, 0x83, 0xfa, 0xff, 0xff], ⟨.call (.rel (-1405)), 5⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x49, 0x01, 0xc5], ⟨.bin .add .q (.reg .r13) (.reg .rax), 3⟩),
   ([0x48, 0xff, 0x04, 0x24], ⟨.un .inc .q (.mem {base := some .rsp}), 4⟩),
   ([0xeb, 0xcd], ⟨.jmp (.rel (-51)), 2⟩),
   ([0x48, 0x89, 0x2c, 0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbp), 4⟩),
   ([0x48, 0x89, 0x6c, 0x24, 0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rbp), 5⟩),
   ([0x4c, 0x3b, 0x6c, 0x24, 0x10], ⟨.bin .cmp .q (.reg .r13) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x0f, 0x83, 0x88, 0x00, 0x00, 0x00], ⟨.jcc .ae 136, 6⟩),
   ([0x48, 0x8b, 0x34, 0x24], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩),
   ([0x4c, 0x39, 0xe6], ⟨.bin .cmp .q (.reg .rsi) (.reg .r12), 3⟩),
   ([0x73, 0x7f], ⟨.jcc .ae 127, 2⟩),
   ([0x48, 0x89, 0x74, 0x24, 0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩),
   ([0x48, 0x89, 0xdf], ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩),
   ([0x48, 0x8d, 0x74, 0x24, 0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48, 0x8b, 0x54, 0x24, 0x18], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48, 0x8d, 0x4c, 0x24, 0x28], ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩),
   ([0xe8, 0x3c, 0xfa, 0xff, 0xff], ⟨.call (.rel (-1476)), 5⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74, 0x50], ⟨.jcc .e 80, 2⟩),
   ([0x48, 0x8b, 0x74, 0x24, 0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48, 0x85, 0xf6], ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩),
   ([0x74, 0x4f], ⟨.jcc .e 79, 2⟩),
   ([0x48, 0xff, 0xce], ⟨.un .dec .q (.reg .rsi), 3⟩),
   ([0x48, 0x89, 0x74, 0x24, 0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩),
   ([0x48, 0x89, 0x74, 0x24, 0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩),
   ([0x48, 0x89, 0xdf], ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩),
   ([0x48, 0x8d, 0x74, 0x24, 0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48, 0x8b, 0x54, 0x24, 0x18], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48, 0x8d, 0x4c, 0x24, 0x28], ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩),
   ([0xe8, 0x04, 0xfa, 0xff, 0xff], ⟨.call (.rel (-1532)), 5⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75, 0xc8], ⟨.jcc .ne (-56), 2⟩),
   ([0x48, 0x8b, 0x04, 0x24], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩),
   ([0x48, 0x8b, 0x4c, 0x24, 0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x8b, 0x14, 0x83],
    ⟨.mov .d (.reg .rdx) (.mem {base := some .rbx, index := some .rax, scale := .s4}), 3⟩),
   ([0x8b, 0x34, 0x8b],
    ⟨.mov .d (.reg .rsi) (.mem {base := some .rbx, index := some .rcx, scale := .s4}), 3⟩),
   ([0x89, 0x14, 0x8b],
    ⟨.mov .d (.mem {base := some .rbx, index := some .rcx, scale := .s4}) (.reg .rdx), 3⟩),
   ([0x89, 0x34, 0x83],
    ⟨.mov .d (.mem {base := some .rbx, index := some .rax, scale := .s4}) (.reg .rsi), 3⟩),
   ([0x49, 0xff, 0xc5], ⟨.un .inc .q (.reg .r13), 3⟩),
   ([0x48, 0xff, 0x04, 0x24], ⟨.un .inc .q (.mem {base := some .rsp}), 4⟩),
   ([0xe9, 0x6d, 0xff, 0xff, 0xff], ⟨.jmp (.rel (-147)), 5⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xc4, 0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   ([0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   ([0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   ([0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 22, 25, 29, 33, 38, 41,
   45, 48, 56, 60, 63, 65, 70, 73, 78, 83, 88, 93, 98, 101, 105,
   107, 111, 116, 121, 127, 131, 134, 136, 141, 144, 149, 154, 159, 164, 169,
   172, 174, 179, 182, 184, 187, 192, 197, 200, 205, 210, 215, 220, 225, 228,
   230, 234, 239, 242, 245, 248, 251, 254, 258, 263, 265, 269, 271, 273, 275,
   277, 278, 279]

def image : List UInt8 := sites.flatMap Prod.fst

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

end Libp2p.KeepOutbound.X86_64
