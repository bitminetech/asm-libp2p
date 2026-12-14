import Models.FanoutClearTopicRISCV64
import Reference.FanoutClearTopic
import Requirements.PeerTopicAtRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

noncomputable section

namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open QEvent.RISCV64 (Machine Observation Site granulesAt)
open VarintLength.RISCV64 (applyPeerWrites patchWord)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  stack : Address
  returnPC : Address
  request : Input

def Call.frameBase (c : Call) : Address := c.stack - 64
def Call.frame (c : Call) : Region := ⟨c.frameBase, 64⟩
def Call.state (c : Call) : Region := ⟨c.request.state, c.request.bytes⟩
def Call.arg (c : Call) : Region := ⟨c.request.query, 16⟩
def Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.leafText (c : Call) : Region := ⟨leaf c.base, PeerTopicAt.RISCV64.executableExtent⟩
def Call.returnText (c : Call) : Region := ⟨c.returnPC, 2⟩
def Call.slot (c : Call) (n : Nat) : Address := address c.frameBase (8 * n)

def Call.slotWord (c : Call) (a : Address) : Prop :=
  ∃ i : Fin 8, a = c.slot i

def Call.flagsWord (c : Call) (a : Address) : Prop :=
  ∃ n, n < c.request.peers ∧ a = c.request.flagsAddress n

def Call.writable (c : Call) (a : Address) : Prop :=
  c.slotWord a ∨ c.flagsWord a ∨ a = c.request.countAddress

def Call.readable (c : Call) (a : Address) : Prop :=
  c.writable a ∨ a = c.request.query ∨ a = address c.request.query 8 ∨
  a = address c.request.state peerCountField ∨
  a = address c.request.state PeerTopicAt.topicCountField ∨
  a = address c.request.state PeerTopicAt.peerTopicOffsetField

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x9 | .x10 | .x11 | .x12 | .x13 | .x14
  | .x18 | .x19 | .x20 => true
  | _ => false

structure Stable (p : Mapping) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

structure Entry (c : Call) (p : Mapping) (s : Machine) : Prop where
  geometry : c.request.Geometry
  pc : s.regs.get? .PC = some c.base
  stateArg : s.regs.get? .x10 = some c.request.state
  inputArg : s.regs.get? .x11 = some c.request.query
  stackReg : s.regs.get? .x2 = some c.stack
  link : s.regs.get? .x1 = some c.returnPC
  textValid : c.text.Valid
  leafValid : c.leafText.Valid
  frameValid : c.frame.Valid
  stackFits : 64 ≤ c.stack.toNat
  stackAligned : c.stack.toNat % 16 = 0
  textEven : c.base.toNat % 2 = 0
  leafEven : (leaf c.base).toNat % 2 = 0
  leafTarget : Sail.BitVec.access (leaf c.base) 0 = 0#1
  returnEven : Sail.BitVec.access c.returnPC 0 = 0#1
  returnExecutable : p.executable c.returnPC
  resumeExecutable : p.executable (resume c.base)
  returnAway : ¬ c.text.Contains c.returnPC ∧ ¬ c.leafText.Contains c.returnPC
  stateReadable : ∀ i < c.request.bytes, p.readable (address c.request.state i)
  stateWord : ∀ offset, offset + 8 ≤ c.request.bytes →
    mappedBytes (p.view s) (address c.request.state offset) 8 =
      c.request.read (address c.request.state offset)
  queryWord : ∀ offset, offset + 8 ≤ 16 →
    mappedBytes (p.view s) (address c.request.query offset) 8 =
      c.request.read (address c.request.query offset)
  wrapper : ImageMapped (p.view s) c.base
  callee : PeerTopicAt.RISCV64.ImageMapped (p.view s) (leaf c.base)
  profile : ∀ t, Stable p s t → VarintLength.RISCV64.DecodeProfile t
  multiply : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span c.text a n ∨ Span c.leafText a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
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
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.writable a → ∀ i < 8, p.ordinary (address (p.physical a) i)
  injectiveFrame : ∀ a b, c.frame.Contains a → c.frame.Contains b → a ≠ b → p.physical a ≠ p.physical b
  injectiveState : ∀ a b, c.state.Contains a → c.state.Contains b → a ≠ b → p.physical a ≠ p.physical b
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

def Call.peerTopic (c : Call) : PeerTopicAt.RISCV64.Call :=
  ⟨leaf c.base, c.request.state, c.slot 5, c.slot 7, resume c.base, c.request.bytes⟩

def Call.regions (c : Call) : List Region :=
  [c.text, c.leafText, c.returnText, c.frame, c.state, c.arg]

def PeerSafe (c : Call) (p : Mapping) (a : Address) : Prop :=
  p.ordinary a ∧ ∀ r ∈ c.regions, ∀ observed, r.Contains observed → p.physical observed ≠ a

def observedLeaf (leafAddress : Address) (event : PeerTopicAt.RISCV64.Observation) : Observation :=
  ⟨event.pc, event.granules, event.data.map fun (a,n) => (event.pc == leafAddress + 22, a, n)⟩

def nestedTrace (c : Call) : List Observation :=
  (PeerTopicAt.RISCV64.trace c.peerTopic).map (observedLeaf (leaf c.base))

def wrapperEvent (c : Call) (n : Nat) (i : Fin 39) : Observation :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 => some (true, c.slot 0, 8)
    | 2 => some (true, c.slot 1, 8)
    | 3 => some (true, c.slot 2, 8)
    | 4 => some (true, c.slot 3, 8)
    | 5 => some (true, c.slot 4, 8)
    | 7 => some (false, c.request.query, 8)
    | 8 => some (false, address c.request.query 8, 8)
    | 11 => some (false, address c.request.state peerCountField, 8)
    | 13 => some (true, c.slot 5, 8)
    | 14 => some (true, c.slot 6, 8)
    | 19 => some (false, c.slot 7, 8)
    | 21 => some (false, c.request.flagsAddress n, 8)
    | 25 => some (true, c.request.flagsAddress n, 8)
    | 26 => some (false, c.request.countAddress, 8)
    | 28 => some (true, c.request.countAddress, 8)
    | 32 => some (false, c.slot 4, 8)
    | 33 => some (false, c.slot 3, 8)
    | 34 => some (false, c.slot 2, 8)
    | 35 => some (false, c.slot 1, 8)
    | 36 => some (false, c.slot 0, 8)
    | _ => none⟩

def leafEvent (c : Call) (o : PeerTopicAt.RISCV64.Observation) : Observation :=
  ⟨o.pc, o.granules, o.data.map fun (a,n) => (o.pc == leaf c.base + 22, a, n)⟩

def iteration (c : Call) (n : Nat) : List Observation :=
  ([11,12,13,14,15,16,17,18] : List (Fin 39)).map (wrapperEvent c n) ++
    (PeerTopicAt.RISCV64.trace c.peerTopic).map (leafEvent c) ++
    ([19,20,21,22,23] : List (Fin 39)).map (wrapperEvent c n) ++
    (if member (c.request.flags n) then ([24,25,26,27,28] : List (Fin 39)) else []).map (wrapperEvent c n) ++
    ([29,30] : List (Fin 39)).map (wrapperEvent c n)

def fullTrace (c : Call) : List Observation :=
  ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 39)).map (wrapperEvent c 0) ++
    (List.range c.request.peers).flatMap (iteration c) ++
    ([11,12,31,32,33,34,35,36,37,38] : List (Fin 39)).map (wrapperEvent c 0)

def regValue (s : Machine) : regidx → Option Address
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 9 => s.regs.get? .x9
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 18 => s.regs.get? .x18
  | _ => none

def observed (base : Address) (site : Site) (s : Machine) : Observation :=
  let pc := address base site.offset
  ⟨pc, granulesAt pc site.encoding, match site.scalar with
    | .LOAD (disp, src, _, _, width) =>
        (regValue s src).map fun a => (false, a + sign_extend (m := 64) disp, width)
    | .STORE (disp, _, src, width) =>
        (regValue s src).map fun a => (true, a + sign_extend (m := 64) disp, width)
    | _ => none⟩

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => QEvent.RISCV64.executeScalar scalar
  | _ => QEvent.RISCV64.executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

inductive Step (base : Address) : Machine → Machine → Observation → Prop
  | wrapper {s t : Machine} (index : Fin 39)
      (atSite : s.regs.get? .PC = some (sitePC base index))
      (fetched : (fetch ()).run s = .ok (QEvent.RISCV64.Encoding.fetchResult (siteAt index).encoding) s)
      (decoded : (siteAt index).encoding.decode.run s = .ok (siteAt index).instr s)
      (retired : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s = .ok true t) :
      Step base s t (observed base (siteAt index) s)
  | peerTopic {s t : Machine} {o : PeerTopicAt.RISCV64.Observation}
      (step : PeerTopicAt.RISCV64.Step (leaf base) (resume base) o s t) :
      Step base s t (observedLeaf (leaf base) o)

inductive Retires (base : Address) : List Observation → Machine → Machine → Prop
  | done (s : Machine) : Retires base [] s s
  | next : Step base s t event → Retires base rest t u → Retires base (event :: rest) s u

def OutsideFrame (c : Call) (p : Mapping) (a : Address) : Prop :=
  ∀ b, c.frame.Contains b → p.physical b ≠ a

def OutsideMemory (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a, OutsideFrame c p a → s.mem[a.toNat]? = t.mem[a.toNat]?

def referenceMemory (c : Call) (p : Mapping) (s : Machine) (n : Nat) : Machine :=
  (c.request.updates n).foldl (fun m (a, v) => patchWord m (p.physical a) v) s

end Libp2p.FanoutClearTopic.RISCV64
