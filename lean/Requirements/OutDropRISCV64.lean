import Models.OutDropRISCV64
import Requirements.CopyRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame
import Proofs.VarintLengthRISCV64Concurrency

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open QEvent.RISCV64 (Machine granulesAt)
open VarintLength.RISCV64 (applyPeerWrites)
open Copy.RISCV64 (DataAccess)

structure Call where
  base : Address
  input : Address
  state : Address
  stack : Address
  returnPC : Address
  lengthWord : Address
  countWord : Address

def Call.frameBase (c : Call) : Address := c.stack - 80

def Call.slot (c : Call) (i : Nat) : Address := c.frameBase + BitVec.ofNat 64 (8 * i)
def Call.payload (c : Call) : Address := c.state + 8

def Call.frame (c : Call) : Region := ⟨c.frameBase, 80⟩
def Call.argument (c : Call) : Region := ⟨c.input, 8⟩
def Call.buffer (c : Call) : Region := ⟨c.state, 8 + capacity⟩
def Call.payloadRegion (c : Call) : Region := ⟨c.payload, capacity⟩
def Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.copyText (c : Call) : Region := ⟨callee c.base, Copy.RISCV64.executableExtent⟩
def Call.returnText (c : Call) : Region := ⟨c.returnPC, 2⟩

def Call.length (c : Call) : Nat := c.lengthWord.toNat
def Call.count (c : Call) : Nat := c.countWord.toNat

def Call.readable (c : Call) (a : Address) : Prop :=
  a = c.input ∨ a = c.state ∨ ∃ i : Fin 10, a = c.slot i.val

def Call.writable (c : Call) (a : Address) : Prop :=
  a = c.state ∨ ∃ i : Fin 10, a = c.slot i.val

def Call.copyInputs (c : Call) : List Region :=
  [⟨c.slot 0, 48⟩, ⟨c.slot 6, 0⟩, c.payloadRegion]

def Call.copyJob (c : Call) : Copy.WordJob :=
  ⟨1, 0, 768, c.countWord, 0, BitVec.ofNat 64 (c.length - c.count)⟩

def Call.regions (c : Call) : List Region :=
  [c.text, c.copyText, c.returnText, c.frame, c.argument, c.buffer]

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x10 | .x11 | .x12
  | .x28 | .x29 | .x30 => true
  | _ => false

structure Stable (p : Placement) (s t : Machine) : Prop where
  regs : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  countArg : s.regs.get? .x10 = some c.input
  stateArg : s.regs.get? .x11 = some c.state
  stackReg : s.regs.get? .x2 = some c.stack
  link : s.regs.get? .x1 = some c.returnPC
  textValid : c.text.Valid
  copyValid : c.copyText.Valid
  bufferValid : c.buffer.Valid
  argumentValid : c.argument.Valid
  frameValid : c.frame.Valid
  stackFits : 80 ≤ c.stack.toNat
  textEven : c.base.toNat % 2 = 0
  copyEven : (callee c.base).toNat % 2 = 0
  copyTarget : Sail.BitVec.access (callee c.base) 0 = 0#1
  returnEven : Sail.BitVec.access c.returnPC 0 = 0#1
  returnExecutable : p.executable c.returnPC
  resumeExecutable : p.executable (resume c.base)
  returnAway : ¬ c.text.Contains c.returnPC ∧ ¬ c.copyText.Contains c.returnPC
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  countMemory : mappedBytes (p.view s) c.input 8 = c.countWord
  lengthMemory : mappedBytes (p.view s) c.state 8 = c.lengthWord
  wrapper : ImageMapped (p.view s) c.base
  copyImage : Copy.RISCV64.ImageMapped (p.view s) (callee c.base)
  profile : ∀ t, Stable p s t → VarintLength.RISCV64.DecodeProfile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.copyText a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, (n = 1 ∨ n = 8) →
    ((n = 8 ∧ c.readable a) ∨ (∃ r ∈ c.copyInputs, Span r a n)) →
    (n = 8 → a.toNat % 8 = 0) → ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  unmasked : ∀ t, Stable p s t → ∀ a n,
    ((n = 8 ∧ c.readable a) ∨ (∃ r ∈ c.copyInputs, Span r a n)) →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → Copy.RISCV64.UserRAM t
  write : ∀ t, Stable p s t → ∀ a, c.writable a ∨ Span c.payloadRegion a 8 →
    a.toNat % 8 = 0 → VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  writeByte : ∀ t, Stable p s t → ∀ a, c.payloadRegion.Contains a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a ∨ Span c.payloadRegion a 8 → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.frame.Contains a ∨ c.buffer.Contains a → p.ordinary (p.physical a)
  injective : ∀ r ∈ [c.frame, c.buffer], ∀ a b, r.Contains a → r.Contains b →
    p.physical a = p.physical b → a = b
  frameProtected : ∀ r ∈ [c.buffer, c.argument, c.text, c.copyText, c.returnText],
    physicalApart p c.frame r
  bufferProtected : ∀ r ∈ [c.argument, c.text, c.copyText, c.returnText],
    physicalApart p c.buffer r
  distinctText : ∀ a, c.text.Contains a → ¬ c.copyText.Contains a

structure Event where
  pc : Address
  fetch : List (Address × Nat)
  data : List DataAccess

def wrapperEvent (c : Call) (i : Fin 30) : Event :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 0 => [⟨c.input, 8, false⟩]
    | 1 => [⟨c.state, 8, false⟩]
    | 7 => [⟨c.slot 7, 8, true⟩]
    | 8 => [⟨c.slot 8, 8, true⟩]
    | 9 => [⟨c.slot 9, 8, true⟩]
    | 11 => [⟨c.slot 0, 8, true⟩]
    | 12 => [⟨c.slot 1, 8, true⟩]
    | 13 => [⟨c.slot 2, 8, true⟩]
    | 14 => [⟨c.slot 3, 8, true⟩]
    | 15 => [⟨c.slot 4, 8, true⟩]
    | 16 => [⟨c.slot 5, 8, true⟩]
    | 22 => [⟨c.slot 7, 8, false⟩]
    | 23 => [⟨c.slot 8, 8, false⟩]
    | 24 => [⟨c.state, 8, true⟩]
    | 25 => [⟨c.slot 9, 8, false⟩]
    | _ => []⟩

def observed (c : Call) (i : Fin 30) (s : Machine) : Event :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match (siteAt i).scalar with
    | .LOAD (offset, reg, _, _, width) =>
      match (rX_bits reg).run s with
      | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, false⟩]
      | .error _ _ => []
    | .STORE (offset, _, reg, width) =>
      match (rX_bits reg).run s with
      | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, true⟩]
      | .error _ _ => []
    | _ => []⟩

def copyEvent (c : Call) (i : Copy.RISCV64.Index) (s : Machine) : Event :=
  let pc := Copy.RISCV64.sitePC (callee c.base) i
  ⟨pc, VarintLength.RISCV64.granulesAt pc (Copy.RISCV64.siteAt i).encoding, Copy.RISCV64.accessAt s i⟩

inductive Step (c : Call) : Machine → Machine → Event → Prop
  | wrapper {s t} (i : Fin 30) : fetchedStep c.base i s t → Step c s t (observed c i s)
  | copy {s t} {i : Copy.RISCV64.Index} :
      Copy.RISCV64.Fetched (callee c.base) i s t → Step c s t (copyEvent c i s)

inductive Retires (c : Call) : List Event → Machine → Machine → Prop
  | done (s : Machine) : Retires c [] s s
  | next : Step c s t event → Retires c tail t u → Retires c (event :: tail) s u

abbrev Peer := Copy.RISCV64.Peer

inductive Interleaves (c : Call) : List Event → List (List Peer) → Machine → Machine → Prop
  | done (s : Machine) (tail : List Peer) : Interleaves c [] [tail] s (applyPeerWrites s tail)
  | next : Step c (applyPeerWrites s batch) t e → Interleaves c trace slots t u →
      Interleaves c (e :: trace) (batch :: slots) s u

def Call.prefix (c : Call) : List Event :=
  (if capacity < c.length then [0,1,2,3,28,29]
   else if c.length < c.count then [0,1,2,3,4,28,29]
   else List.ofFn (fun i : Fin 21 => (⟨i.val, by omega⟩ : Fin 30))).map (wrapperEvent c)

def Call.suffix (c : Call) : List Event :=
  if c.count ≤ c.length ∧ c.length ≤ capacity then ([21,22,23,24,25,26,27] : List (Fin 30)).map (wrapperEvent c) else []

def Call.middle (c : Call) : List Copy.RISCV64.Index :=
  if c.count ≤ c.length ∧ c.length ≤ capacity then Copy.RISCV64.callTrace c.copyJob (c.slot 6) c.payload else []

def Call.middleAccess (c : Call) : List DataAccess :=
  if c.count ≤ c.length ∧ c.length ≤ capacity then Copy.RISCV64.callAccess c.copyJob (c.slot 0) (c.slot 6) c.payload else []

def Trace (c : Call) (events : List Event) : Prop :=
  events.map (fun e => (e.pc, e.fetch)) =
    (c.prefix.map fun e => (e.pc, e.fetch)) ++
    (c.middle.map fun i =>
      let pc := Copy.RISCV64.sitePC (callee c.base) i
      (pc, VarintLength.RISCV64.granulesAt pc (Copy.RISCV64.siteAt i).encoding)) ++
    (c.suffix.map fun e => (e.pc, e.fetch)) ∧
  events.flatMap Event.data = c.prefix.flatMap Event.data ++ c.middleAccess ++ c.suffix.flatMap Event.data

end Libp2p.OutDrop.RISCV64
