import X86.Semantics

namespace Libp2p.VarintPut.X86_64
open X86

/-- Linked writer image shared by Linux, Windows and macOS. LLVM independently
    checks the leaf decoder’s instruction boundaries, operations and targets. -/
def image : List UInt8 :=
  [0x48,0x8b,0x17,0x48,0xc7,0x46,0x08,0x00,0x00,0x00,0x00,
   0x48,0xc7,0x46,0x10,0x00,0x00,0x00,0x00,0x48,0x8d,0x4e,0x08,
   0x48,0x81,0xfa,0x80,0x00,0x00,0x00,0x72,0x12,0x89,0xd0,
   0x0d,0x80,0x00,0x00,0x00,0x88,0x01,0x48,0xff,0xc1,
   0x48,0xc1,0xea,0x07,0xeb,0xe5,0x88,0x11,0x48,0xff,0xc1,
   0x48,0x29,0xf1,0x48,0x83,0xe9,0x08,0x48,0x89,0x0e,0x31,0xc0,0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x17 :: _ => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩
  | 0x48 :: 0xc7 :: 0x46 :: d :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.mem {base := some .rsi, disp := d.toBitVec.signExtend 64}) (.imm 0), 8⟩
  | 0x48 :: 0x8d :: 0x4e :: 0x08 :: _ => some ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩
  | 0x48 :: 0x81 :: 0xfa :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩
  | 0x72 :: d :: _ => some ⟨.jcc .b (d.toBitVec.signExtend 64), 2⟩
  | 0x89 :: 0xd0 :: _ => some ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩
  | 0x0d :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .or .d (.reg .rax) (.imm 128), 5⟩
  | 0x88 :: 0x01 :: _ => some ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩
  | 0x48 :: 0xff :: 0xc1 :: _ => some ⟨.un .inc .q (.reg .rcx), 3⟩
  | 0x48 :: 0xc1 :: 0xea :: 0x07 :: _ => some ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel (d.toBitVec.signExtend 64)), 2⟩
  | 0x88 :: 0x11 :: _ => some ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩
  | 0x48 :: 0x29 :: 0xf1 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩
  | 0x48 :: 0x83 :: 0xe9 :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩
  | 0x48 :: 0x89 :: 0x0e :: _ => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def offsets : List Nat := [0,3,11,19,23,30,32,34,39,41,44,48,50,52,55,58,62,65,67]

def instructions : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 0), 8⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.imm 0), 8⟩,
   ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩, ⟨.jcc .b 18, 2⟩,
   ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩, ⟨.bin .or .d (.reg .rax) (.imm 128), 5⟩,
   ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩, ⟨.un .inc .q (.reg .rcx), 3⟩,
   ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩, ⟨.jmp (.rel (-27)), 2⟩,
   ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩, ⟨.un .inc .q (.reg .rcx), 3⟩,
   ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩, ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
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

structure Observation where
  pc : Val
  width : Nat
  read : Option (Val × Nat)
  write : Option (Val × Nat)

def observe (s : Cpu) (i : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov width (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, width.bytes), none⟩
  | .mov width (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, width.bytes)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

/-- Fetch and retire until the first return to the given caller address. -/
inductive Replay (base stop : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : s.rip = stop → Replay base stop s [] s
  | next {s final : Cpu} {i : Instr} {trace : List Observation} :
      s.ms = none → s.rip ≠ stop → fetch base s = some i →
      Replay base stop (step i s) trace final →
      Replay base stop s (observe s i :: trace) final

def Within (read write : Val → Prop) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p, n) → ∀ j < n, read (p + BitVec.ofNat 64 j)) ∧
  (∀ p n, o.write = some (p, n) → ∀ j < n, write (p + BitVec.ofNat 64 j))

def Region (base : Val) (size : Nat) (address : Val) : Prop :=
  ∃ j < size, address = base + BitVec.ofNat 64 j

def CallRead (s : Cpu) (a : Val) : Prop := Region s.regs.rdi 8 a ∨ Region s.regs.rsp 8 a

def setupTrace (base input out : Val) : List Observation :=
  [⟨base, 3, some (input, 8), none⟩, ⟨base + 3#64, 8, none, some (out + 8#64, 8)⟩,
   ⟨base + 11#64, 8, none, some (out + 16#64, 8)⟩, ⟨base + 19#64, 4, none, none⟩]

def continuedTrace (base cursor : Val) : List Observation :=
  [⟨base + 23#64, 7, none, none⟩, ⟨base + 30#64, 2, none, none⟩, ⟨base + 32#64, 2, none, none⟩,
   ⟨base + 34#64, 5, none, none⟩, ⟨base + 39#64, 2, none, some (cursor, 1)⟩, ⟨base + 41#64, 3, none, none⟩,
   ⟨base + 44#64, 4, none, none⟩, ⟨base + 48#64, 2, none, none⟩]

def terminalTrace (base cursor out stack : Val) : List Observation :=
  [⟨base + 23#64, 7, none, none⟩, ⟨base + 30#64, 2, none, none⟩, ⟨base + 50#64, 2, none, some (cursor, 1)⟩,
   ⟨base + 52#64, 3, none, none⟩, ⟨base + 55#64, 3, none, none⟩, ⟨base + 58#64, 4, none, none⟩,
   ⟨base + 62#64, 3, none, some (out, 8)⟩, ⟨base + 65#64, 2, none, none⟩, ⟨base + 67#64, 1, some (stack, 8), none⟩]

def loopTrace (base out stack : Val) (fuel : Nat) (cursor value : Val) : List Observation :=
  match fuel with
  | 0 => terminalTrace base cursor out stack
  | fuel + 1 =>
    if value.toNat < 128 then terminalTrace base cursor out stack
    else continuedTrace base cursor ++ loopTrace base out stack fuel (cursor + 1#64) (value >>> 7)

def callTrace (base : Val) (s : Cpu) : List Observation :=
  setupTrace base s.regs.rdi s.regs.rsi ++ loopTrace base s.regs.rsi s.regs.rsp 9
    (s.regs.rsi + 8#64) (s.mem.readSize .q s.regs.rdi)

/-- A finite fetched execution prefix with its instruction and data observations. -/
inductive Runs (base : Val) (read write : Val → Prop) : List Observation → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Runs base read write [] s s
  | step {s final : Cpu} {i : Instr} {event : Observation} {events : List Observation} :
      s.ms = none → fetch base s = some i → observe s i = event → Within read write (observe s i) →
      Runs base read write events (step i s) final → Runs base read write (event :: events) s final

end Libp2p.VarintPut.X86_64
