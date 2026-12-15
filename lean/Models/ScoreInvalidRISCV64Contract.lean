import Requirements.BehaviourPenaltyRISCV64Equal
import Requirements.MsPutRISCV64Equal
import Models.HeapFreeRISCV64Path
import Models.ScoreInvalidRISCV64
import Requirements.ScoreInvalid
import Models.IdxFindRISCV64Contract
import Proofs.MplexHeaderRISCV64Frame

noncomputable section
namespace Libp2p.ScoreInvalid.RISCV64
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
  | .PC | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

def Call.arg (c : Call) : Region := ⟨c.input,24⟩
def Call.conn (c : Call) : Region := ⟨c.state,c.q.size⟩
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.add (c : Call) : BehaviourPenalty.RISCV64.Call :=
  ⟨c.base+104,c.caller,cell c.state c.q,c.input+16⟩

def Call.owned (c : Call) (a : Address) :=
  active c.q ∧ ∃ i < 8, a = cell c.state c.q + word i
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (a = c.input+8 ∨ a = c.state+920 ∨ a = c.state+1344 ∨
    a = topicSlot c.state c.q ∨ a = topicSlot c.state c.q+8 ∨ a = c.input ∨
    a = c.state+1352 ∨ a = c.state+1360 ∨ a = cell c.state c.q ∨ a = c.input+16)

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference .riscv64 (storeWord p) c.state c.q s

def Initialized (s : Machine) :=
  ∀ i : BitVec 5, ∃ w, s.regs.get? (BehaviourPenalty.RISCV64.physicalReg i.toNat).1 = some w

def Ready (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.mem = s.mem ∧ t.regs.get? .PC = some (c.base+104) ∧
  t.regs.get? .x10 = some (cell c.state c.q) ∧ t.regs.get? .x11 = some (c.input+16) ∧ Initialized t

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  inputPtr : s.regs.get? .x11 = some c.input
  gprs : Initialized s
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
  apart : ∀ a, c.owned a → ∀ b, c.text.Contains b ∨ c.arg.Contains b → p.physical b ≠ p.physical a
  bodyImage : BehaviourPenalty.RISCV64.ImageMapped (p.view s) (c.base+104)
  add : active c.q → ∀ t, Ready c p s t → BehaviourPenalty.RISCV64.Entry c.add p t

def event (base : Address) (i : Fin 26) (data : Option (Address × Nat) := none) : Observation :=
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
  [event c.base 15 (some (c.input,8)), event c.base 16 (some (c.state+1352,8)), event c.base 17, event c.base 18, event c.base 19 (some (c.state+1360,8)), event c.base 20, event c.base 21, event c.base 22, event c.base 23, event c.base 24, event c.base 25]

def Run (c : Call) (p : Mapping) (s : Machine) (events : List BehaviourPenalty.RISCV64.TraceEvent)
    (t : Machine) :=
  ∃ v, Segment c.base c.caller s (visits c) v ∧
    if active c.q then BehaviourPenalty.RISCV64.Run c.add p v events t else t = v ∧ events = []

end Libp2p.ScoreInvalid.RISCV64
