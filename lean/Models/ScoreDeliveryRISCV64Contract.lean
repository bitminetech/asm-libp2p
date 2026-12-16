import Models.ScoreDeliveryRISCV64
import Requirements.ScoreDelivery
import Requirements.ScoreInvalidRISCV64Equal

noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  input : Address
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
def Call.frame (c : Call) := c.stack-64
def Call.localMem (c : Call) : Region := ⟨c.frame,64⟩
def Call.arg (c : Call) : Region := ⟨c.input,24⟩
def Call.conn (c : Call) : Region := ⟨c.state,c.q.size⟩

def Call.firstPtr (c : Call) := cell c.state c.q + 24
def Call.meshPtr (c : Call) := cell c.state c.q + 32
def Call.counter (c : Call) (a : Address) := a = c.firstPtr ∨ a = c.meshPtr
def Call.child (c : Call) (a : Address) : BehaviourPenalty.RISCV64.Call :=
  ⟨c.base-368,c.base+168,a,c.frame+48⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.arg.Contains a ∨ (∃ i < 2, a = address c.caller i) ∨
    (∃ i < 344, a = address (c.base-368) i)
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+16 ∨ a = c.frame+24 ∨
    a = c.frame+32 ∨ a = c.frame+40 ∨ a = c.frame+48
def Call.writable (c : Call) (a : Address) := c.localWord a ∨ c.counter a
def Call.owned (c : Call) (a : Address) :=
  c.localMem.Contains a ∨ ∃ p, c.counter p ∧ ∃ i < 8, a = address p i
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (a = c.input+8 ∨ a = c.state+920 ∨ a = c.state+1344 ∨
    a = topicSlot c.state c.q ∨ a = topicSlot c.state c.q+8 ∨ a = c.input ∨
    a = c.state+1352 ∨ a = c.state+1360 ∨ a = cell c.state c.q ∨ a = c.input+16 ∨
    a = topicSlot c.state c.q+368 ∨ a = topicSlot c.state c.q+400 ∨ c.writable a)

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def raised (prior : Controls) (bits : BitVec 5) : Controls :=
  match prior with
  | (some ctl,some status) =>
    (some (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange ctl 7 5 (_get_Fcsr_FRM ctl))
      4 0 (_get_Fcsr_FFLAGS ctl ||| bits)),
     some (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange status 14 13 3#2) 63 63 1#1))
  | _ => prior

def stepFlags (prior : Controls) (old cap : Word) : Controls :=
  let post := raised prior (BehaviourPenalty.RISCV64.raisedFlags (increase .riscv64 old).2)
  if signaling cap then raised post 16 else post

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference .riscv64 (storeWord p) c.state c.q s

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.input
  gprs : ScoreInvalid.RISCV64.Initialized s
  argValid : c.arg.Valid
  inputAligned : c.input.toNat % 8 = 0
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  connValid : c.conn.Valid
  image : ImageMapped (p.view s) c.base
  borrow : ∀ a, c.arg.Contains a → ¬c.conn.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  inputs : Inputs (loadWord p s) c.state c.input c.q
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  multiply : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ sub, (currentlyEnabled .Ext_Zmmul).run t = .ok sub t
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
  space : 64 ≤ c.stack.toNat
  extent : 368 ≤ c.base.toNat
  separate : ∀ a, c.localMem.Contains a → ¬c.conn.Contains a
  aligned : ∀ a, c.readable a 8 → a.toNat % 8 = 0
  limits : ∀ a, c.writable a → a ≠ topicSlot c.state c.q+368 ∧ a ≠ topicSlot c.state c.q+400
  inside : ∀ a, c.counter a → ∀ i < 8, c.conn.Contains (address a i)
  isolated : ∀ a, c.writable a → ∀ b, c.readable b 8 → a ≠ b →
    ∀ i < 8, ∀ j < 8, p.physical (address b j) ≠ address (p.physical a) i
  body : BehaviourPenalty.RISCV64.ImageMapped (p.view s) (c.base-368)
  add : ∀ a, c.counter a → ∀ t, Stable p s t →
    t.regs.get? .PC = some (c.base-368) → t.regs.get? .x1 = some (c.base+168) →
    t.regs.get? .x2 = some c.frame → t.regs.get? .x10 = some a →
    t.regs.get? .x11 = some (c.frame+48) → BehaviourPenalty.RISCV64.Entry (c.child a) p t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

def event (base : Address) (i : Fin 80) (data : Option (Address × Nat) := none) : Observation :=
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


def visits (c : Call) : List Observation := route c.q
  [event c.base 0 (some (c.input+8,8)), event c.base 1 (some (c.state+920,8)), event c.base 2]
  [event c.base 3 (some (c.state+1344,8)), event c.base 4, event c.base 5, event c.base 6, event c.base 7, event c.base 8 (some (topicSlot c.state c.q,8)), event c.base 9]
  [event c.base 10 (some (topicSlot c.state c.q+8,8)), event c.base 11, event c.base 12]
  [event c.base 13, event c.base 14]
  [event c.base 15, event c.base 16 (some (c.input,8)), event c.base 17 (some (c.state+1352,8)), event c.base 18, event c.base 19, event c.base 20 (some (c.state+1360,8)), event c.base 21, event c.base 22, event c.base 23, event c.base 24, event c.base 25 (some (c.input+16,8)), event c.base 26 (some (cell c.state c.q,8)), event c.base 27]

def start (c : Call) : List Observation :=
  [event c.base 28, event c.base 29 (some (c.frame,8)), event c.base 30 (some (c.frame+8,8)), event c.base 31 (some (c.frame+16,8)), event c.base 32 (some (c.frame+24,8)), event c.base 33, event c.base 34 (some (c.frame+48,8)), event c.base 35]

def firstPrep (c : Call) : List Observation :=
  [event c.base 36, event c.base 37 (some (topicSlot c.state c.q+368,8))]

def invoke (c : Call) : List Observation :=
  [event c.base 38 (some (c.frame+32,8)), event c.base 39 (some (c.frame+40,8)), event c.base 40, event c.base 41]

def reload (c : Call) (a : Address) : List Observation :=
  [event c.base 42 (some (c.frame+32,8)), event c.base 43 (some (c.frame+40,8)), event c.base 44 (some (a,8)), event c.base 45, event c.base 46, event c.base 47]

def testMesh (c : Call) : List Observation :=
  [event c.base 68 (some (c.frame+24,8)), event c.base 69]

def meshPrep (c : Call) : List Observation :=
  [event c.base 70 (some (c.frame+24,8)), event c.base 71 (some (c.frame+8,8)), event c.base 72 (some (c.frame+16,8)), event c.base 73, event c.base 74 (some (topicSlot c.state c.q+400,8)), event c.base 75]

def epilogue (c : Call) : List Observation :=
  [event c.base 76 (some (c.frame,8)), event c.base 77, event c.base 78, event c.base 79]

end Libp2p.ScoreDelivery.RISCV64
