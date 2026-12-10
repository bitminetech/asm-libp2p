import X86.Semantics
import Reference.PBSize
import Models.VarintLengthX86_64Trace

namespace Libp2p.PBSize.X86_64

open X86

def image : List UInt8 :=
  [0x4c, 0x8b, 0x07, 0x4c, 0x8b, 0x0e, 0x49, 0xc1, 0xe0, 0x03,
   0x49, 0x83, 0xc8, 0x02, 0x4d, 0x89, 0xca, 0xb9, 0x02, 0x00, 0x00, 0x00,
   0x49, 0x81, 0xf8, 0x80, 0x00, 0x00, 0x00, 0x72, 0x09, 0x49, 0xc1, 0xe8, 0x07,
   0x48, 0xff, 0xc1, 0xeb, 0xee, 0x49, 0x81, 0xfa, 0x80, 0x00, 0x00, 0x00, 0x72, 0x09,
   0x49, 0xc1, 0xea, 0x07, 0x48, 0xff, 0xc1, 0xeb, 0xee, 0x49, 0x01, 0xc9,
   0x72, 0x06, 0x4c, 0x89, 0x0a, 0x31, 0xc0, 0xc3, 0xb8, 0x05, 0x00, 0x00, 0x00, 0xc3]

def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x07 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
  | 0x4c :: 0x8b :: 0x0e :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rsi }), 3⟩
  | 0x49 :: 0xc1 :: 0xe0 :: count :: _ => some ⟨.shift .shl .q (.reg .r8) (.imm8 count.toBitVec), 4⟩
  | 0x49 :: 0x83 :: 0xc8 :: amount :: _ => some ⟨.bin .or .q (.reg .r8) (.imm (amount.toBitVec.signExtend 64)), 4⟩
  | 0x4d :: 0x89 :: 0xca :: _ => some ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩
  | 0xb9 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩
  | 0x49 :: 0x81 :: 0xf8 :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩
  | 0x49 :: 0x81 :: 0xfa :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩
  | 0x72 :: displacement :: _ => some ⟨.jcc .b (displacement.toBitVec.signExtend 64), 2⟩
  | 0x49 :: 0xc1 :: 0xe8 :: count :: _ => some ⟨.shift .shr .q (.reg .r8) (.imm8 count.toBitVec), 4⟩
  | 0x49 :: 0xc1 :: 0xea :: count :: _ => some ⟨.shift .shr .q (.reg .r10) (.imm8 count.toBitVec), 4⟩
  | 0x48 :: 0xff :: 0xc1 :: _ => some ⟨.un .inc .q (.reg .rcx), 3⟩
  | 0xeb :: displacement :: _ => some ⟨.jmp (.rel (displacement.toBitVec.signExtend 64)), 2⟩
  | 0x49 :: 0x01 :: 0xc9 :: _ => some ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩
  | 0x4c :: 0x89 :: 0x0a :: _ => some ⟨.mov .q (.mem { base := some .rdx }) (.reg .r9), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xb8 :: 0x05 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 5), 5⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩,
   ⟨.mov .q (.reg .r9) (.mem { base := some .rsi }), 3⟩,
   ⟨.shift .shl .q (.reg .r8) (.imm8 3), 4⟩,
   ⟨.bin .or .q (.reg .r8) (.imm 2), 4⟩,
   ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩,
   ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩,
   ⟨.jcc .b 9, 2⟩,
   ⟨.shift .shr .q (.reg .r8) (.imm8 7), 4⟩,
   ⟨.un .inc .q (.reg .rcx), 3⟩,
   ⟨.jmp (.rel (-18)), 2⟩,
   ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩,
   ⟨.jcc .b 9, 2⟩,
   ⟨.shift .shr .q (.reg .r10) (.imm8 7), 4⟩,
   ⟨.un .inc .q (.reg .rcx), 3⟩,
   ⟨.jmp (.rel (-18)), 2⟩,
   ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩,
   ⟨.jcc .b 6, 2⟩,
   ⟨.mov .q (.mem { base := some .rdx }) (.reg .r9), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 5), 5⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 3, 6, 10, 14, 17, 22, 29, 31, 35, 38,
  40, 47, 49, 53, 56, 58, 61, 63, 66, 68, 69, 74]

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

def sitePC (base : Val) (i : Fin 23) : Val := base + BitVec.ofNat 64 offsets[i.val]

inductive StepAt (base : Val) (site : Fin 23) : Cpu → Cpu → Prop where
  | exec {s} (pc : s.rip = sitePC base site) (running : s.ms = none)
      (fetched : fetch base s = some instructions[site.val]!) :
      StepAt base site s (step instructions[site.val]! s)

inductive Run (base : Val) : List (Fin 23) → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Run base [] s s
  | next {i s t final trail} : StepAt base i s t → Run base trail t final → Run base (i :: trail) s final

def loopSite (first : Bool) (offset : Fin 5) : Fin 23 :=
  ⟨(if first then 6 else 11) + offset.val, by cases first <;> simp <;> omega⟩

def loopSites (first : Bool) : List (Fin 23) := List.ofFn (loopSite first)

def loopExitSites (first : Bool) : List (Fin 23) := [loopSite first 0, loopSite first 1]

def loopPath (first : Bool) (n : Nat) : List (Fin 23) :=
  (List.replicate n (loopSites first)).flatten ++ loopExitSites first

def finishPath (overflow : Bool) : List (Fin 23) :=
  if overflow then [16, 17, 21, 22] else [16, 17, 18, 19, 20]

def callPath (field length : UInt64) : List (Fin 23) :=
  [0, 1, 2, 3, 4, 5] ++ loopPath true (VarintLength.reference (key field) - 1) ++
    loopPath false (VarintLength.reference length - 1) ++ finishPath (decide (2^64 ≤ size field length))

abbrev Writes := List (Val × BitVec 8)

def Outside (base : Val) (width : Nat) (a : Val) : Prop :=
  ∀ i < width, base + BitVec.ofNat 64 i ≠ a

def access (regs : Regs) (site : Fin 23) : Option Val :=
  if site = 0 then some regs.rdi else if site = 1 then some regs.rsi
  else if site = 18 then some regs.rdx else if site = 20 ∨ site = 22 then some regs.rsp else none

def advanceStack (regs : Regs) (site : Fin 23) : Regs :=
  if site = 20 ∨ site = 22 then { regs with rsp := regs.rsp + 8 } else regs

def accessRegs (regs : Regs) : Regs := { (default : Regs) with
  rdi := regs.rdi, rsi := regs.rsi, rdx := regs.rdx, rsp := regs.rsp }

def publicTrace : Regs → List (Fin 23) → List (Fin 23 × Option Val)
  | _, [] => []
  | regs, i :: tail => (i, access regs i) :: publicTrace (advanceStack regs i) tail

/-- Actual fetched steps with their load, store or return-stack address. -/
inductive Observed (base : Val) : List (Fin 23 × Option Val) → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Observed base [] s s
  | next {i s t final trail} :
      StepAt base i s t → Observed base trail t final →
      Observed base ((i, access s.regs i) :: trail) s final

def Safe (base : Val) (trace : List (Fin 23 × Option Val)) (a : Val) : Prop :=
  Outside base image.length a ∧ ∀ event ∈ trace, ∀ p, event.2 = some p → Outside p 8 a

inductive Interleaves (base : Val) : List (Fin 23 × Option Val) → List Writes → Cpu → Cpu → Prop where
  | done (s : Cpu) (peer : Writes) :
      Interleaves base [] [peer] s (VarintLength.X86_64.applyStateWrites s peer)
  | next {s t final i trail schedule} (peer : Writes)
      (cpu : StepAt base i (VarintLength.X86_64.applyStateWrites s peer) t)
      (tail : Interleaves base trail schedule t final) :
      Interleaves base ((i, access (VarintLength.X86_64.applyStateWrites s peer).regs i) :: trail)
        (peer :: schedule) s final

inductive FirstReturn (base stop : Val) : List (Fin 23) → Cpu → Cpu → Prop where
  | done {s : Cpu} : s.rip = stop → FirstReturn base stop [] s s
  | next {i s t final trail} : s.rip ≠ stop → StepAt base i s t →
      FirstReturn base stop trail t final → FirstReturn base stop (i :: trail) s final

def preserved (regs : Regs) : Regs := { regs with rax := 0, rcx := 0, r8 := 0, r9 := 0, r10 := 0, rsp := 0 }

end Libp2p.PBSize.X86_64
