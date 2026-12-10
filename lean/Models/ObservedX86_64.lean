import X86.Semantics

namespace Libp2p.Observed.X86_64

open X86

structure Access where
  write : Bool
  address : Val
  width : Nat

def accesses (s : Cpu) (inst : Instr) : List Access :=
  let next := s.rip + BitVec.ofNat 64 inst.len
  match inst.op with
  | .mov size (.mem dst) _ => [⟨true, dst.addr s next, size.bytes⟩]
  | .mov size _ (.mem src) => [⟨false, src.addr s next, size.bytes⟩]
  | .ret => [⟨false, s.regs.rsp, 8⟩]
  | _ => []

def Access.At (base : Val) (capacity : Nat) (access : Access) : Prop :=
  ∃ off, off + access.width ≤ capacity ∧ access.address = base + BitVec.ofNat 64 off

def Scope (entry : Cpu) (access : Access) : Prop :=
  if access.write then access.At entry.regs.rdx 32
  else access.At entry.regs.rdi 32 ∨ access.At entry.regs.rsi 8 ∨ access.At entry.regs.rsp 8

def image : List UInt8 :=
  [0x4c, 0x8b, 0x06, 0x4c, 0x8b, 0x0f, 0x4c, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x47, 0x10, 0x4c, 0x8b,
   0x5f, 0x18, 0x48, 0x89, 0xd7, 0x48, 0xc7, 0x47, 0x08, 0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x47,
   0x10, 0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x47, 0x18, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc2,
   0x08, 0x49, 0x83, 0xf9, 0x06, 0x74, 0x0c, 0xc6, 0x02, 0x04, 0x89, 0x42, 0x01, 0x48, 0x83, 0xc2,
   0x05, 0xeb, 0x0f, 0xc6, 0x02, 0x29, 0x48, 0x89, 0x42, 0x01, 0x4c, 0x89, 0x5a, 0x09, 0x48, 0x83,
   0xc2, 0x11, 0x4d, 0x85, 0xc0, 0x75, 0x08, 0xc6, 0x02, 0x06, 0x48, 0xff, 0xc2, 0xeb, 0x0b, 0xc6,
   0x02, 0x91, 0xc6, 0x42, 0x01, 0x02, 0x48, 0x83, 0xc2, 0x02, 0x4c, 0x89, 0xd0, 0x89, 0xc1, 0xc1,
   0xe9, 0x08, 0x88, 0x0a, 0x88, 0x42, 0x01, 0x48, 0x83, 0xc2, 0x02, 0x4d, 0x85, 0xc0, 0x74, 0x0b,
   0xc6, 0x02, 0xcd, 0xc6, 0x42, 0x01, 0x03, 0x48, 0x83, 0xc2, 0x02, 0x48, 0x29, 0xfa, 0x48, 0x83,
   0xea, 0x08, 0x48, 0x89, 0x17, 0x31, 0xc0, 0xc3]

/-- Decode the precise instruction forms admitted at this internal entry. -/
def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x06 :: _ => some ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩
  | 0x4c :: 0x8b :: 0x0f :: _ => some ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩
  | 0x4c :: 0x8b :: 0x57 :: 0x08 :: _ => some ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 8}), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩
  | 0x4c :: 0x8b :: 0x5f :: 0x18 :: _ => some ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 24}), 4⟩
  | 0x48 :: 0x89 :: 0xd7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩
  | 0x48 :: 0xc7 :: 0x47 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm (0)), 8⟩
  | 0x48 :: 0xc7 :: 0x47 :: 0x10 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.imm (0)), 8⟩
  | 0x48 :: 0xc7 :: 0x47 :: 0x18 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.imm (0)), 8⟩
  | 0x48 :: 0x83 :: 0xc2 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rdx) (.imm (8)), 4⟩
  | 0x49 :: 0x83 :: 0xf9 :: 0x06 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.imm (6)), 4⟩
  | 0x74 :: 0x0c :: _ => some ⟨.jcc .e 12, 2⟩
  | 0xc6 :: 0x02 :: 0x04 :: _ => some ⟨.mov .b (.mem {base := some .rdx}) (.imm (4)), 3⟩
  | 0x89 :: 0x42 :: 0x01 :: _ => some ⟨.mov .d (.mem {base := some .rdx, disp := 1}) (.reg .rax), 3⟩
  | 0x48 :: 0x83 :: 0xc2 :: 0x05 :: _ => some ⟨.bin .add .q (.reg .rdx) (.imm (5)), 4⟩
  | 0xeb :: 0x0f :: _ => some ⟨.jmp (.rel 15), 2⟩
  | 0xc6 :: 0x02 :: 0x29 :: _ => some ⟨.mov .b (.mem {base := some .rdx}) (.imm (41)), 3⟩
  | 0x48 :: 0x89 :: 0x42 :: 0x01 :: _ => some ⟨.mov .q (.mem {base := some .rdx, disp := 1}) (.reg .rax), 4⟩
  | 0x4c :: 0x89 :: 0x5a :: 0x09 :: _ => some ⟨.mov .q (.mem {base := some .rdx, disp := 9}) (.reg .r11), 4⟩
  | 0x48 :: 0x83 :: 0xc2 :: 0x11 :: _ => some ⟨.bin .add .q (.reg .rdx) (.imm (17)), 4⟩
  | 0x4d :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
  | 0x75 :: 0x08 :: _ => some ⟨.jcc .ne 8, 2⟩
  | 0xc6 :: 0x02 :: 0x06 :: _ => some ⟨.mov .b (.mem {base := some .rdx}) (.imm (6)), 3⟩
  | 0x48 :: 0xff :: 0xc2 :: _ => some ⟨.un .inc .q (.reg .rdx), 3⟩
  | 0xeb :: 0x0b :: _ => some ⟨.jmp (.rel 11), 2⟩
  | 0xc6 :: 0x02 :: 0x91 :: _ => some ⟨.mov .b (.mem {base := some .rdx}) (.imm (-111)), 3⟩
  | 0xc6 :: 0x42 :: 0x01 :: 0x02 :: _ => some ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.imm (2)), 4⟩
  | 0x48 :: 0x83 :: 0xc2 :: 0x02 :: _ => some ⟨.bin .add .q (.reg .rdx) (.imm (2)), 4⟩
  | 0x4c :: 0x89 :: 0xd0 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩
  | 0x89 :: 0xc1 :: _ => some ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩
  | 0xc1 :: 0xe9 :: 0x08 :: _ => some ⟨.shift .shr .d (.reg .rcx) (.imm8 8), 3⟩
  | 0x88 :: 0x0a :: _ => some ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩
  | 0x88 :: 0x42 :: 0x01 :: _ => some ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.reg .rax), 3⟩
  | 0x74 :: 0x0b :: _ => some ⟨.jcc .e 11, 2⟩
  | 0xc6 :: 0x02 :: 0xcd :: _ => some ⟨.mov .b (.mem {base := some .rdx}) (.imm (-51)), 3⟩
  | 0xc6 :: 0x42 :: 0x01 :: 0x03 :: _ => some ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.imm (3)), 4⟩
  | 0x48 :: 0x29 :: 0xfa :: _ => some ⟨.bin .sub .q (.reg .rdx) (.reg .rdi), 3⟩
  | 0x48 :: 0x83 :: 0xea :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rdx) (.imm (8)), 4⟩
  | 0x48 :: 0x89 :: 0x17 :: _ => some ⟨.mov .q (.mem {base := some .rdi}) (.reg .rdx), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def offsets : List Nat := [0, 3, 6, 10, 14, 18, 21, 29, 37, 45, 49, 53, 55, 58, 61, 65, 67, 70, 74, 78, 82, 85, 87, 90, 93, 95, 98, 102, 106, 109, 111, 114, 116, 119, 123, 126, 128, 131, 135, 139, 142, 146, 149, 151]

def instructions : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩,
   ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 8}), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩,
   ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 24}), 4⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm (0)), 8⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.imm (0)), 8⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.imm (0)), 8⟩,
   ⟨.bin .add .q (.reg .rdx) (.imm (8)), 4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm (6)), 4⟩,
   ⟨.jcc .e 12, 2⟩,
   ⟨.mov .b (.mem {base := some .rdx}) (.imm (4)), 3⟩,
   ⟨.mov .d (.mem {base := some .rdx, disp := 1}) (.reg .rax), 3⟩,
   ⟨.bin .add .q (.reg .rdx) (.imm (5)), 4⟩,
   ⟨.jmp (.rel 15), 2⟩,
   ⟨.mov .b (.mem {base := some .rdx}) (.imm (41)), 3⟩,
   ⟨.mov .q (.mem {base := some .rdx, disp := 1}) (.reg .rax), 4⟩,
   ⟨.mov .q (.mem {base := some .rdx, disp := 9}) (.reg .r11), 4⟩,
   ⟨.bin .add .q (.reg .rdx) (.imm (17)), 4⟩,
   ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩,
   ⟨.jcc .ne 8, 2⟩,
   ⟨.mov .b (.mem {base := some .rdx}) (.imm (6)), 3⟩,
   ⟨.un .inc .q (.reg .rdx), 3⟩,
   ⟨.jmp (.rel 11), 2⟩,
   ⟨.mov .b (.mem {base := some .rdx}) (.imm (-111)), 3⟩,
   ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.imm (2)), 4⟩,
   ⟨.bin .add .q (.reg .rdx) (.imm (2)), 4⟩,
   ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩,
   ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩,
   ⟨.shift .shr .d (.reg .rcx) (.imm8 8), 3⟩,
   ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩,
   ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.reg .rax), 3⟩,
   ⟨.bin .add .q (.reg .rdx) (.imm (2)), 4⟩,
   ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩,
   ⟨.jcc .e 11, 2⟩,
   ⟨.mov .b (.mem {base := some .rdx}) (.imm (-51)), 3⟩,
   ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.imm (3)), 4⟩,
   ⟨.bin .add .q (.reg .rdx) (.imm (2)), 4⟩,
   ⟨.bin .sub .q (.reg .rdx) (.reg .rdi), 3⟩,
   ⟨.bin .sub .q (.reg .rdx) (.imm (8)), 4⟩,
   ⟨.mov .q (.mem {base := some .rdi}) (.reg .rdx), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

theorem image_decode : offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

/-- The candidate image must be present in memory at the function's entry. -/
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

def path (ipv6 quic : Bool) : List Nat :=
  List.range 12 ++ (if ipv6 then [16, 17, 18, 19] else [12, 13, 14, 15]) ++ [20, 21] ++
  (if quic then [25, 26, 27] else [22, 23, 24]) ++ List.range' 28 8 ++
  (if quic then [36, 37, 38] else []) ++ [39, 40, 41, 42, 43]

end Libp2p.Observed.X86_64
