import Models.WantsPartialRISCV64
import Requirements.PartialFlagsRISCV64Equal
import Requirements.TopicAtRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

noncomputable section

namespace Libp2p.WantsPartial.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open QEvent.RISCV64 (Machine Observation granulesAt)
open VarintLength.RISCV64 (applyPeerWrites patchWord)

structure Call where
  base : Address
  state : Address
  query : Address
  output : Address
  stack : Address
  stop : Address
  input : Input

def Call.frameBase (c : Call) : Address := c.stack - 48#64
def Call.slot (c : Call) (i : Nat) : Address := c.frameBase + BitVec.ofNat 64 (8 * i)
def Call.frame (c : Call) : Region := ⟨c.frameBase, 48⟩
def Call.stateRegion (c : Call) : Region := ⟨c.state, c.input.bytes⟩
def Call.queryRegion (c : Call) : Region := ⟨c.query, 16⟩
def Call.outputRegion (c : Call) : Region := ⟨c.output, 8⟩
def Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.flagsText (c : Call) : Region := ⟨flagsEntry c.base, PartialFlags.RISCV64.executableExtent⟩
def Call.topicText (c : Call) : Region := ⟨topicEntry c.base, TopicAt.RISCV64.executableExtent⟩
def Call.returnText (c : Call) : Region := ⟨c.stop, 2⟩
def Call.index (c : Call) : Address := c.query + 8
def Call.topicWord (c : Call) : Address :=
  PartialFlags.offset c.state
    (TopicAt.slotOffset c.input.topicTable.toNat c.input.topic.toNat + topicFlagsOffset)
def Call.flagsInput (c : Call) : PartialFlags.Input :=
  {c.input.toInput with output := c.slot 4}
def Call.flagsCall (c : Call) : PartialFlags.RISCV64.CallData := ⟨c.flagsInput, c.input.bytes⟩
def Call.topicCall (c : Call) : TopicAt.RISCV64.Call :=
  ⟨topicEntry c.base, c.state, c.index, c.slot 5, topicResume c.base, c.input.bytes⟩

def Call.writable (c : Call) (a : Address) : Prop :=
  a = c.output ∨ ∃ i : Fin 6, a = c.slot i.val
def Call.readable (c : Call) (a : Address) : Prop :=
  (∃ i : Fin 6, a = c.slot i.val) ∨ a = c.topicWord ∨
  PartialFlags.RISCV64.Borrowed c.state c.query c.flagsCall a 8 ∨
  TopicAt.RISCV64.Readable c.topicCall a

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x13 => true
  | _ => false

structure Stable (p : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  output : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame p.ordinary s t

def Call.regions (c : Call) : List Region :=
  [c.text, c.flagsText, c.topicText, c.returnText, c.frame, c.stateRegion, c.queryRegion, c.outputRegion]

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  layout : c.input.Geometry
  stateInput : c.input.state = c.state
  queryInput : c.input.query = c.query
  outputInput : c.input.output = c.output
  sizeWord : (mappedBytes (p.view s) c.state 8).toNat = c.input.bytes
  snapshot : ∀ a, c.input.read a = mappedBytes (p.view s) a 8
  pc : s.regs.get? .PC = some c.base
  stateArg : s.regs.get? .x10 = some c.state
  queryArg : s.regs.get? .x11 = some c.query
  outputArg : s.regs.get? .x12 = some c.output
  stackReg : s.regs.get? .x2 = some c.stack
  link : s.regs.get? .x1 = some c.stop
  stackFits : 48 ≤ c.stack.toNat
  stackAligned : c.stack.toNat % 16 = 0
  valid : ∀ r ∈ c.regions, r.Valid
  textEven : c.base.toNat % 2 = 0
  flagsEven : (flagsEntry c.base).toNat % 2 = 0
  topicEven : (topicEntry c.base).toNat % 2 = 0
  stopEven : Sail.BitVec.access c.stop 0 = 0#1
  resumes : p.executable (flagsResume c.base) ∧ p.executable (topicResume c.base)
  stopExecutable : p.executable c.stop
  stopOutside : ¬ c.text.Contains c.stop ∧ ¬ c.flagsText.Contains c.stop ∧ ¬ c.topicText.Contains c.stop
  wrapper : ImageMapped (p.view s) c.base
  flagsImage : PartialFlags.RISCV64.ImageMapped (p.view s) (flagsEntry c.base)
  topicImage : TopicAt.RISCV64.ImageMapped (p.view s) (topicEntry c.base)
  profile : ∀ t, Stable p s t → TopicAt.RISCV64.Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.flagsText a n ∨ Span c.topicText a n) →
      ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  stateReadable : ∀ i < c.input.bytes, p.readable (c.state + BitVec.ofNat 64 i)
  read : ∀ t, Stable p s t → ∀ a, c.readable a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  unmasked : ∀ t, Stable p s t → ∀ a, c.readable a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.writable a → ∀ i < 8, p.ordinary (p.physical (a + BitVec.ofNat 64 i))
  frameInjective : ∀ a b, c.frame.Contains a → c.frame.Contains b → a ≠ b → p.physical a ≠ p.physical b
  framePhysical : ∀ r ∈ [c.text, c.flagsText, c.topicText, c.returnText, c.stateRegion, c.queryRegion, c.outputRegion],
    physicalApart p c.frame r
  outputPhysical : ∀ r ∈ [c.text, c.flagsText, c.topicText, c.returnText, c.stateRegion, c.queryRegion],
    physicalApart p c.outputRegion r

def PeerSafe (c : Call) (p : Placement) (a : Address) : Prop :=
  p.ordinary a ∧ ∀ r ∈ c.regions, ∀ x, r.Contains x → p.physical x ≠ a

def wrapperEvent (c : Call) (i : Fin 27) : Observation :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 => some (true, c.slot 0, 8)
    | 2 => some (true, c.slot 1, 8)
    | 3 => some (true, c.slot 2, 8)
    | 4 => some (true, c.slot 3, 8)
    | 7 | 12 => some (false, c.slot 1, 8)
    | 8 => some (false, c.slot 2, 8)
    | 13 => some (false, c.slot 5, 8)
    | 15 => some (false, c.topicWord, 8)
    | 17 => some (false, c.slot 4, 8)
    | 21 => some (false, c.slot 3, 8)
    | 22 => some (true, c.output, 8)
    | 24 => some (false, c.slot 0, 8)
    | _ => none⟩

def observed (base : Address) (i : Fin 27) (s : Machine) : Observation :=
  let pc := sitePC base i
  let sp := s.regs.get? .x2
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 => sp.map fun a => (true, a, 8)
    | 2 => sp.map fun a => (true, a + 8, 8)
    | 3 => sp.map fun a => (true, a + 16, 8)
    | 4 => sp.map fun a => (true, a + 24, 8)
    | 7 | 12 => sp.map fun a => (false, a + 8, 8)
    | 8 => sp.map fun a => (false, a + 16, 8)
    | 13 => sp.map fun a => (false, a + 40, 8)
    | 15 => (s.regs.get? .x5).map fun a => (false, a + 8, 8)
    | 17 => sp.map fun a => (false, a + 32, 8)
    | 21 => sp.map fun a => (false, a + 24, 8)
    | 22 => (s.regs.get? .x12).map fun a => (true, a, 8)
    | 24 => sp.map fun a => (false, a, 8)
    | _ => none⟩

def flagsEvent (c : Call) (event : PartialFlags.RISCV64.Observation) : Observation :=
  ⟨event.pc, event.granules, event.data.map fun (a,n) => (event.pc == flagsEntry c.base + 80, a, n)⟩
def topicEvent (c : Call) (event : TopicAt.RISCV64.Observation) : Observation :=
  ⟨event.pc, event.granules, event.data.map fun (a,n) => (event.pc == topicEntry c.base + 16, a, n)⟩

inductive Step (c : Call) : Machine → Machine → Observation → Prop
  | wrapper {s t} (i : Fin 27) : fetchedStep c.base i s t → Step c s t (observed c.base i s)
  | flags {s t} (site : PartialFlags.RISCV64.Site)
      (within : site ∈ PartialFlags.RISCV64.sites)
      (pc : s.regs.get? .PC = some (flagsEntry c.base + BitVec.ofNat 64 site.offset))
      (fetch : (LeanRV64D.Functions.fetch ()).run s =
        .ok (Handle.RISCV64.Encoding.fetchResult site.encoding) s)
      (decode : site.encoding.decode.run s = .ok site.instr s)
      (retirement : (PartialFlags.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t) :
      Step c s t (flagsEvent c (PartialFlags.RISCV64.observe (flagsEntry c.base) site s))
  | topic {s t event} : TopicAt.RISCV64.Step (topicEntry c.base) (topicResume c.base) event s t →
      Step c s t (topicEvent c event)

inductive Retires (c : Call) : List Observation → Machine → Machine → Prop
  | done (s : Machine) : Retires c [] s s
  | next : Step c s t event → Retires c tail t u → Retires c (event :: tail) s u

abbrev Peer := Address × BitVec 8

inductive Interleaves (c : Call) : List Observation → List (List Peer) → Machine → Machine → Prop
  | done (s : Machine) (tail : List Peer) : Interleaves c [] [tail] s (applyPeerWrites s tail)
  | cpu : Step c (applyPeerWrites s batch) t event → Interleaves c trace slots t u →
      Interleaves c (event :: trace) (batch :: slots) s u

def trace (c : Call) : List Observation :=
  ([0,1,2,3,4,5,6] : List (Fin 27)).map (wrapperEvent c) ++
  (PartialFlags.RISCV64.publicTrace (flagsEntry c.base) c.flagsCall).map (flagsEvent c) ++
  ([7,8,9,10,11] : List (Fin 27)).map (wrapperEvent c) ++
  (TopicAt.RISCV64.trace c.topicCall).map (topicEvent c) ++
  ([12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] : List (Fin 27)).map (wrapperEvent c)

def finalState (c : Call) (p : Placement) (s : Machine) : Machine :=
  let lr := patchWord s (p.physical (c.slot 0)) c.stop
  let state := patchWord lr (p.physical (c.slot 1)) c.state
  let query := patchWord state (p.physical (c.slot 2)) c.query
  let out := patchWord query (p.physical (c.slot 3)) c.output
  let flags := patchWord out (p.physical (c.slot 4)) c.flagsInput.result
  let topic := patchWord flags (p.physical (c.slot 5))
    (BitVec.ofNat 64 (TopicAt.slotOffset c.input.topicTable.toNat c.input.topic.toNat))
  patchWord topic (p.physical c.output) c.input.outcome

def Run (c : Call) (s t : Machine) : Prop := Retires c (trace c) s t

end Libp2p.WantsPartial.RISCV64
