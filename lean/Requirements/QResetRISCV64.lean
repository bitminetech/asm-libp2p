import Models.QResetRISCV64
import Reference.QReset
import Requirements.QEventRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open QEvent.RISCV64 (Machine Observation granulesAt)
open VarintLength.RISCV64 (applyPeerWrites patchWord)

variable [relocation : Placement]

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  events : Address
  input : Address
  stack : Address
  returnPC : Address
  request : Input

def Call.frameBase (c : Call) : Address := c.stack - 48
def Call.frame (c : Call) : Region := ⟨c.frameBase, 48⟩
def Call.state (c : Call) : Region := ⟨c.events, c.request.header.size.toNat⟩
def Call.arg (c : Call) : Region := ⟨c.input, 8⟩
def Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.leafText (c : Call) : Region := ⟨leaf c.base, QEvent.RISCV64.executableExtent⟩
def Call.returnText (c : Call) : Region := ⟨c.returnPC, 2⟩
def Call.slot (c : Call) (n : Nat) : Address := c.frameBase + BitVec.ofNat 64 n
def Call.queue (c : Call) (n : Nat) : Address := c.events + BitVec.ofNat 64 n
def Call.offer (c : Call) : QEvent.RISCV64.Call :=
  ⟨leaf c.base, c.events, c.frameBase, c.slot 16, sequential c.base 11, reservation c.request⟩

def Call.slotWord (c : Call) (a : Address) : Prop :=
  ∃ i : Fin 6, a = c.slot (8 * i.val)

def Call.recordWord (c : Call) (a : Address) : Prop :=
  c.request.fits ∧ (a = c.queue 16 ∨ ∃ i : Fin 4, a = c.queue ((reservation c.request).offset + 8 * i.val))

def Call.writable (c : Call) (a : Address) : Prop := c.slotWord a ∨ c.recordWord a

def Call.readable (c : Call) (a : Address) : Prop :=
  c.slotWord a ∨ a = c.input ∨ a = c.queue 0 ∨ a = c.queue 16

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x10 | .x11 | .x12
  | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (p : Mapping) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

structure Entry (c : Call) (p : Mapping) (s : Machine) : Prop where
  layout : QRoom.EventListCapacity c.request.header
  pc : s.regs.get? .PC = some c.base
  stateArg : s.regs.get? .x10 = some c.events
  streamArg : s.regs.get? .x11 = some c.input
  stackReg : s.regs.get? .x2 = some c.stack
  link : s.regs.get? .x1 = some c.returnPC
  textValid : c.text.Valid
  leafValid : c.leafText.Valid
  stateValid : c.state.Valid
  inputValid : c.arg.Valid
  frameValid : c.frame.Valid
  stackFits : 48 ≤ c.stack.toNat
  textEven : c.base.toNat % 2 = 0
  leafEven : (leaf c.base).toNat % 2 = 0
  leafTarget : Sail.BitVec.access (leaf c.base) 0 = 0#1
  returnEven : Sail.BitVec.access c.returnPC 0 = 0#1
  returnExecutable : p.executable c.returnPC
  resumeExecutable : p.executable (sequential c.base 11)
  returnAway : ¬ c.text.Contains c.returnPC ∧ ¬ c.leafText.Contains c.returnPC
  stateAligned : c.events.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  stateReadable : ∀ i < c.request.header.size.toNat, p.readable (c.queue i)
  stackReadable : ∀ i < 48, p.readable (c.slot i)
  streamWord : mappedBytes (p.view s) c.input 8 = c.request.stream
  sizeWord : mappedBytes (p.view s) (c.queue 0) 8 = c.request.header.size
  countWord : mappedBytes (p.view s) (c.queue 16) 8 = c.request.header.count
  wrapper : ImageMapped (p.view s) c.base
  callee : QEvent.RISCV64.ImageMapped (p.view s) (leaf c.base)
  profile : ∀ t, Stable p s t → VarintLength.RISCV64.DecodeProfile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.leafText a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, c.readable a → ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  unmasked : ∀ t, Stable p s t → ∀ a, c.readable a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable a → VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.writable a → ∀ i < 8, p.ordinary (p.physical a + BitVec.ofNat 64 i)
  injectiveFrame : ∀ a b, c.frame.Contains a → c.frame.Contains b → a ≠ b → p.physical a ≠ p.physical b
  frameState : physicalApart p c.frame c.state
  frameInput : physicalApart p c.frame c.arg
  frameText : physicalApart p c.frame c.text
  frameLeaf : physicalApart p c.frame c.leafText
  frameReturn : physicalApart p c.frame c.returnText
  stateText : physicalApart p c.state c.text
  stateLeaf : physicalApart p c.state c.leafText
  stateInput : physicalApart p c.state c.arg
  stateReturn : physicalApart p c.state c.returnText
  textLeaf : physicalApart p c.text c.leafText
  textApart : ∀ a, c.text.Contains a → ¬ c.leafText.Contains a

def Call.regions (c : Call) : List Region := [c.text, c.leafText, c.returnText, c.frame, c.state, c.arg]
def PeerSafe (c : Call) (p : Mapping) (address : Address) : Prop :=
  p.ordinary address ∧ ∀ r ∈ c.regions, ∀ a, r.Contains a → p.physical a ≠ address

def wrapperEvent (c : Call) (i : Fin 21) : Observation :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 => some (true, c.slot 40, 8)
    | 2 => some (false, c.input, 8)
    | 3 => some (true, c.slot 24, 8)
    | 4 => some (true, c.slot 32, 8)
    | 6 => some (true, c.slot 0, 8)
    | 8 => some (true, c.slot 8, 8)
    | 13 => some (false, c.slot 24, 8)
    | 14 => some (false, c.slot 16, 8)
    | 16 => some (false, c.slot 32, 8)
    | 17 => some (true, c.queue ((reservation c.request).offset + 16), 8)
    | 18 => some (false, c.slot 40, 8)
    | _ => none⟩

def observed (c : Call) (i : Fin 21) (s : Machine) : Observation :=
  let pc := sitePC c.base i
  let stack := s.regs.get? .x2
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 => stack.map fun p => (true, p + 40, 8)
    | 2 => (s.regs.get? .x11).map fun p => (false, p, 8)
    | 3 => stack.map fun p => (true, p + 24, 8)
    | 4 => stack.map fun p => (true, p + 32, 8)
    | 6 => stack.map fun p => (true, p, 8)
    | 8 => stack.map fun p => (true, p + 8, 8)
    | 13 => stack.map fun p => (false, p + 24, 8)
    | 14 => stack.map fun p => (false, p + 16, 8)
    | 16 => stack.map fun p => (false, p + 32, 8)
    | 17 => (s.regs.get? .x5).map fun p => (true, p + 16, 8)
    | 18 => stack.map fun p => (false, p + 40, 8)
    | _ => none⟩

inductive Step (c : Call) : Machine → Machine → Observation → Prop
  | wrapper {s t} (i : Fin 21) : fetchedStep c.base i s t → Step c s t (observed c i s)
  | callee {s t e} : QEvent.RISCV64.Step c.offer.base c.offer.stop e s t → Step c s t e

inductive Retires (c : Call) : List Observation → Machine → Machine → Prop
  | done (s : Machine) : Retires c [] s s
  | next : Step c s t event → Retires c tail t u → Retires c (event :: tail) s u

abbrev Peer := Address × BitVec 8

inductive Interleaves (c : Call) : Machine → List Observation → List (List Peer) → Machine → Prop
  | done (s : Machine) (tail : List Peer) : Interleaves c s [] [tail] (applyPeerWrites s tail)
  | cpu : Step c (applyPeerWrites s batch) t e → Interleaves c t trace slots u →
      Interleaves c s (e :: trace) (batch :: slots) u

def prefixTrace (c : Call) : List Observation :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 21)).map (wrapperEvent c)

def suffixTrace (c : Call) : List Observation :=
  (([12] : List (Fin 21)) ++ (if c.request.fits then [13, 14, 15, 16, 17] else []) ++
    [18, 19, 20]).map (wrapperEvent c)

def trace (c : Call) : List Observation :=
  prefixTrace c ++ QEvent.RISCV64.trace c.offer ++ suffixTrace c

def stackWrites (c : Call) (p : Mapping) (s : Machine) : Machine :=
  let link := patchWord s (p.physical (c.slot 40)) c.returnPC
  let state := patchWord link (p.physical (c.slot 24)) c.events
  let stream := patchWord state (p.physical (c.slot 32)) c.request.stream
  let kind := patchWord stream (p.physical (c.slot 0)) kind
  patchWord kind (p.physical (c.slot 8)) (BitVec.ofNat 64 size)

def result (c : Call) (p : Mapping) (s : Machine) : Machine :=
  let t := stackWrites c p s
  match reference c.request with
  | none => t
  | some d =>
    let counted := patchWord t (p.physical (c.queue 16)) (BitVec.ofNat 64 d.count)
    let coded := patchWord counted (p.physical (c.queue (d.offset+24))) d.record.code
    let sized := patchWord coded (p.physical (c.queue d.offset)) d.record.size
    let tagged := patchWord sized (p.physical (c.queue (d.offset+8))) d.record.kind
    let offset := patchWord tagged (p.physical (c.slot 16)) (BitVec.ofNat 64 d.offset)
    patchWord offset (p.physical (c.queue (d.offset+16))) d.record.stream

end Libp2p.QReset.RISCV64
