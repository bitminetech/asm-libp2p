import X86.Semantics

namespace Libp2p.VarintGet.X86_64

open X86


/-- Exact byte sequences of the core ABI leaf linked on Linux, macOS and Windows. -/
def sites : List (List UInt8 × Instr) :=
  [([0x4c,0x8b,0x5e,0x08], ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x48,0x8b,0x36], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩),
   ([0x45,0x31,0xc0], ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩),
   ([0x45,0x31,0xc9], ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩),
   ([0x31,0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   ([0x49,0x39,0xf1], ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩),
   ([0x73,0x4f], ⟨.jcc .ae 79, 2⟩),
   ([0x46,0x0f,0xb6,0x14,0x0f], ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, index := some .r9}), 5⟩),
   ([0x49,0xff,0xc1], ⟨.un .inc .q (.reg .r9), 3⟩),
   ([0x49,0x83,0xf9,0x0a], ⟨.bin .cmp .q (.reg .r9) (.imm 10), 4⟩),
   ([0x74,0x1a], ⟨.jcc .e 26, 2⟩),
   ([0x44,0x89,0xd0], ⟨.mov .d (.reg .rax) (.reg .r10), 3⟩),
   ([0x83,0xe0,0x7f], ⟨.bin .and .d (.reg .rax) (.imm 127), 3⟩),
   ([0x48,0xd3,0xe0], ⟨.shift .shl .q (.reg .rax) .cl, 3⟩),
   ([0x49,0x01,0xc0], ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x83,0xc1,0x07], ⟨.bin .add .d (.reg .rcx) (.imm 7), 3⟩),
   ([0x41,0xf7,0xc2,0x80,0x00,0x00,0x00], ⟨.bin .test .d (.reg .r10) (.imm 128), 7⟩),
   ([0x75,0xd5], ⟨.jcc .ne (-43), 2⟩),
   ([0xeb,0x2d], ⟨.jmp (.rel 45), 2⟩),
   ([0x45,0x85,0xd2], ⟨.bin .test .d (.reg .r10) (.reg .r10), 3⟩),
   ([0x74,0x28], ⟨.jcc .e 40, 2⟩),
   ([0x41,0x81,0xe2,0xfe,0x00,0x00,0x00], ⟨.bin .and .d (.reg .r10) (.imm 254), 7⟩),
   ([0x41,0x81,0xfa,0x80,0x00,0x00,0x00], ⟨.bin .cmp .d (.reg .r10) (.imm 128), 7⟩),
   ([0x75,0x06], ⟨.jcc .ne 6, 2⟩),
   ([0x49,0x83,0xfb,0x0a], ⟨.bin .cmp .q (.reg .r11) (.imm 10), 4⟩),
   ([0x74,0x0c], ⟨.jcc .e 12, 2⟩),
   ([0x45,0x31,0xc0], ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩),
   ([0x49,0xc7,0xc1,0xff,0xff,0xff,0xff], ⟨.mov .q (.reg .r9) (.imm (-1)), 7⟩),
   ([0xeb,0x06], ⟨.jmp (.rel 6), 2⟩),
   ([0x45,0x31,0xc0], ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩),
   ([0x45,0x31,0xc9], ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩),
   ([0x4c,0x89,0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩),
   ([0x4c,0x89,0x4a,0x08], ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .r9), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat :=
  [0,4,7,10,13,15,18,20,25,28,32,34,37,40,43,46,49,56,58,60,63,65,72,79,81,85,87,90,97,99,102,105,108,112,114]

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

structure Observation where
  pc : Val
  width : Nat
  read : Option (Val × Nat)
  write : Option (Val × Nat)
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov width (.reg _) (.mem ea)
  | .movx _ _ width _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, width.bytes), none⟩
  | .mov width (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, width.bytes)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

abbrev Site := Fin 35

def stepAt (site : Site) (s : Cpu) : Cpu := step instructions[site.val] s

def eventAt (site : Site) (s : Cpu) : Observation := observe s instructions[site.val]

inductive Run (base : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) : Run base s [] s
  | next {s final : Cpu} {inst : Instr} {events : List Observation}
      (running : s.ms = none) (fetched : fetch base s = some inst)
      (rest : Run base (step inst s) events final) :
      Run base s (observe s inst :: events) final

def ValidAt (base : Val) (site : Site) (s : Cpu) : Prop :=
  ImageLoaded base s.mem ∧ s.ms = none ∧ s.rip = base + BitVec.ofNat 64 offsets[site.val]

def ValidPath (base : Val) : List Site → Cpu → Prop
  | [], _ => True
  | site :: rest, s => ValidAt base site s ∧ ValidPath base rest (stepAt site s)

def replay : List Site → Cpu → Cpu × List Observation
  | [], s => (s, [])
  | site :: rest, s =>
    let tail := replay rest (stepAt site s)
    (tail.1, eventAt site s :: tail.2)

end Libp2p.VarintGet.X86_64
