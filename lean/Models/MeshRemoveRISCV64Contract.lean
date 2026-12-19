import Models.MeshRemoveRISCV64
import Requirements.MeshRemove
import Requirements.ScoreInvalidRISCV64Equal
import Requirements.ScoreMeshLeaveRISCV64Equal

noncomputable section
namespace Libp2p.MeshRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  cell : Address
  topic : Address
  time : Address
  scoring : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .PC | .x1 | .x2 | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → r ≠ .fcsr → r ≠ .mstatus → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

  control : BehaviourPenalty.RISCV64.Control (s.regs.get? .fcsr) (s.regs.get? .mstatus)
    (t.regs.get? .fcsr) (t.regs.get? .mstatus)
  initialized : ScoreInvalid.RISCV64.Initialized s → ScoreInvalid.RISCV64.Initialized t

abbrev Trace := ScoreInvalid.RISCV64.Trace
abbrev Controls := Option (BitVec 32) × Option (BitVec 64)
def controls (s : Machine) : Controls := (s.regs.get? .fcsr, s.regs.get? .mstatus)
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-32
def Call.localMem (c : Call) : Region := ⟨c.frame,32⟩
def Call.conn (c : Call) : Region := ⟨c.cell,64⟩
def Call.child (c : Call) : ScoreMeshLeave.RISCV64.Call :=
  ⟨c.base+21200,c.cell,c.topic,c.time,c.scoring,c.frame,c.base+20,c.q.departure⟩
def Call.source (c : Call) (a : Address) :=
  (Region.mk c.time 8).Contains a ∨ (Region.mk c.scoring 8).Contains a
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.source a ∨ (∃ i < 2, a = address c.caller i) ∨
    (∃ i < ScoreMeshLeave.RISCV64.executableExtent, a = address c.child.base i) ∨
    (∃ i < Decay.RISCV64.executableExtent, a = address c.child.child.base i)
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+24
def Call.counter (c : Call) (a : Address) := a = c.cell ∨ a = c.topic+288 ∨ a = c.cell+40
def Call.writable (c : Call) (a : Address) := c.localWord a ∨ c.counter a
def Call.stackBytes (c : Call) (a : Address) := c.localMem.Contains a ∨ c.child.localMem.Contains a
def Call.owned (c : Call) (a : Address) :=
  c.localMem.Contains a ∨ (∃ p, c.counter p ∧ ∃ i < 8, a = address p i) ∨ c.child.localMem.Contains a
def Call.field (c : Call) (a : Address) := c.counter a ∨ c.child.field a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.field a ∨ c.localWord a)

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def result (c : Call) (p : Mapping) (s : Machine) :=
  update .riscv64 c.q (storeWord p) c.cell c.topic s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  cellPtr : s.regs.get? .x10 = some c.cell
  topicPtr : s.regs.get? .x11 = some c.topic
  timePtr : s.regs.get? .x12 = some c.time
  scoringPtr : s.regs.get? .x13 = some c.scoring
  gprs : ScoreInvalid.RISCV64.Initialized s
  valid : valid c.q
  buffers : Buffers c.cell c.topic c.time c.scoring
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  textValid : c.text.Valid
  connValid : c.conn.Valid
  image : ImageMapped (p.view s) c.base
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  childOutside : ∀ site ∈ ScoreMeshLeave.RISCV64.sites, c.child.base + word site.offset ≠ c.caller
  nestedOutside : ∀ site ∈ Decay.RISCV64.sites, c.child.child.base + word site.offset ≠ c.caller
  stackAligned : c.stack.toNat % 16 = 0
  inputs : Inputs (loadWord p s) c.cell c.topic c.time c.scoring c.q
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t

  floatProfile : ∀ t, Stable p s t → BehaviourPenalty.RISCV64.Profile t
  frameValid : c.localMem.Valid
  space : 80 ≤ c.stack.toNat
  extent : c.base.toNat + 21836 ≤ 2^64
  separate : ∀ a, c.localMem.Contains a → ¬c.conn.Contains a ∧ ¬c.source a
  frameAway : ∀ a, c.localWord a → ¬c.field a
  aligned : ∀ a, c.readable a 8 → a.toNat % 8 = 0
  isolated : ∀ a, c.writable a → ∀ b, c.readable b 8 → a ≠ b →
    ∀ i < 8, ∀ j < 8, p.physical (address b j) ≠ address (p.physical a) i
  body : ScoreMeshLeave.RISCV64.ImageMapped (p.view s) c.child.base
  squareImage : Decay.RISCV64.ImageMapped (p.view s) c.child.child.base
  nestedApart : ∀ x, c.child.localMem.Contains x → ∀ a, c.readable a 8 → ∀ j < 8,
    p.physical (address a j) ≠ p.physical x
  finishPC : p.executable (c.base+20)
  environment : ∀ t, Stable p s t →
    ScoreMeshLeave.RISCV64.ImageMapped (p.view t) c.child.base →
    Decay.RISCV64.ImageMapped (p.view t) c.child.child.base →
    t.regs.get? .PC = some c.child.base → t.regs.get? .x1 = some (c.base+20) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some c.cell →
    t.regs.get? .x11 = some c.topic → t.regs.get? .x12 = some c.time →
    t.regs.get? .x13 = some c.scoring → c.frame.toNat % 16 = 0 →
    ScoreMeshLeave.Buffers c.cell c.topic c.time c.scoring →
    ScoreMeshLeave.Inputs (loadWord p t) c.cell c.topic c.time c.scoring c.q.departure →
    p.executable (c.base+20) →
    ScoreMeshLeave.RISCV64.Boundary c.child p t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 16) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) : Segment base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final

end Libp2p.MeshRemove.RISCV64
