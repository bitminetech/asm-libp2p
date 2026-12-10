import X86.Semantics

namespace Libp2p.VarintLength.X86_64

open X86

/-- Instruction image built by the pinned toolchain for the local x86-64 leaf.
Artifact correspondence is a separate obligation. -/
def image : List UInt8 :=
  [0x48, 0x8b, 0x17, 0xb8, 0x01, 0x00, 0x00, 0x00,
   0x48, 0x81, 0xfa, 0x80, 0x00, 0x00, 0x00, 0x72, 0x09,
   0x48, 0xc1, 0xea, 0x07, 0x48, 0xff, 0xc0, 0xeb, 0xee,
   0x48, 0x89, 0x06, 0x31, 0xc0, 0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x17 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0x48 :: 0x81 :: 0xfa :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩
  | 0x72 :: displacement :: _ => some ⟨.jcc .b (displacement.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0xc1 :: 0xea :: amount :: _ => some ⟨.shift .shr .q (.reg .rdx) (.imm8 amount.toBitVec), 4⟩
  | 0x48 :: 0xff :: 0xc0 :: _ => some ⟨.un .inc .q (.reg .rax), 3⟩
  | 0xeb :: displacement :: _ => some ⟨.jmp (.rel (displacement.toBitVec.signExtend 64)), 2⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩,
   ⟨.jcc .b 9, 2⟩,
   ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩,
   ⟨.un .inc .q (.reg .rax), 3⟩,
   ⟨.jmp (.rel (-18)), 2⟩,
   ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 3, 8, 15, 17, 21, 24, 26, 29, 31]

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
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

/-- A finite fetched execution prefix with an exact instruction count. -/
inductive Runs (base : Val) : Nat → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Runs base 0 s s
  | step {s final : Cpu} {i : Instr} {n : Nat} :
      s.ms = none → fetch base s = some i → Runs base n (step i s) final →
      Runs base (n + 1) s final

/-- An exact finite fetched trace; unlike Replay, this permits intermediate prefixes. -/
inductive Retires (base : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Retires base s [] s
  | next {s final : Cpu} {i : Instr} {trace : List Observation} :
      s.ms = none → fetch base s = some i →
      Retires base (step i s) trace final →
      Retires base s (observe s i :: trace) final

end Libp2p.VarintLength.X86_64
