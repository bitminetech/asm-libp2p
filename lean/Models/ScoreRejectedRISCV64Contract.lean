import Models.ScoreRejectedRISCV64
import Requirements.ScoreRejected
import Requirements.ScoreInvalidRISCV64Equal

noncomputable section
namespace Libp2p.ScoreRejected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  request : Address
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
def raised (prior : Controls) (r : ScoreInvalid.Request) : Controls :=
  if ScoreInvalid.active r then
    match prior with
    | (some ctl,some status) =>
      let bits := BehaviourPenalty.RISCV64.raisedFlags (ScoreInvalid.increment .riscv64 r).2
      (some (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange ctl 7 5 (_get_Fcsr_FRM ctl))
        4 0 (_get_Fcsr_FFLAGS ctl ||| bits)),
       some (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange status 14 13 3#2) 63 63 1#1))
    | _ => prior
  else prior
def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-64
def Call.localMem (c : Call) : Region := ⟨c.frame,64⟩
def Call.input (c : Call) := c.frame+40

def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.cfg.size⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,48⟩
def Call.inner (c : Call) (x : Delivery) : ScoreInvalid.RISCV64.Call :=
  ⟨c.base+2064,c.state,c.input,c.frame,c.base+76,charge c.q.cfg x⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+8 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨
    a = c.frame+40 ∨ a = c.frame+48 ∨ a = c.frame+56
def Call.edits (c : Call) (a : Address) :=
  (∃ i : Fin 40, a = address (c.frame+24) i.val) ∨ c.stateMem.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  (n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8)) ∨
    (n = 2 ∧ ∃ i < 13, a = first c.request + word (2 * i))
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ ∃ x ∈ c.q.rows, (c.inner x).readable a n

def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v
def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p s c.frame c.caller) (c.frame+8) c.state
def half (p : Mapping) (s : Machine) (a : Word) : Word := (mappedBytes (p.view s) a 2).zeroExtend 64
def started (c : Call) (p : Mapping) (s : Machine) :=
  initRequest (storeWord p) c.input c.q.cfg (spills c p s)
def after (c : Call) (p : Mapping) :=
  applyOne .riscv64 c.q.cfg (storeWord p) c.state c.input id
def finish (c : Call) (p : Mapping) :=
  reference .riscv64 c.q.cfg (storeWord p) c.state c.input id
def result (c : Call) (p : Mapping) (s : Machine) :=
  finish c p (first c.request) c.q.rows (started c p s)

def RowsAt (c : Call) (p : Mapping) (s : Machine) :
    Address → List Delivery → Machine → Controls → Prop
  | _, [], _, _ => True
  | a, x::xs, m, f =>
    half p m a = word x.peer ∧ c.readable a 2 ∧ a.toNat % 2 = 0 ∧
    (∀ t : Machine, Stable p s t → t.regs.get? .PC = some (c.base+2064) →
      t.regs.get? .x1 = some (c.base+76) → t.regs.get? .x2 = some c.frame →
      t.regs.get? .x10 = some c.state → t.regs.get? .x11 = some c.input →
      t.mem = (prepare (storeWord p) c.input a x xs m).mem → controls t = f →
      ScoreInvalid.RISCV64.Boundary (c.inner x) p t) ∧
    RowsAt c p s (a+2) xs (after c p a x xs m) (raised f (charge c.q.cfg x))

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  requestPtr : s.regs.get? .x11 = some c.request
  gprs : ScoreInvalid.RISCV64.Initialized s
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 64 ≤ c.stack.toNat
  stateValid : c.stateMem.Valid
  requestValid : c.requestMem.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, (∃ j : Fin 16, a = address c.frame j.val) → ¬c.edits a
  separate : ∀ a, c.localMem.Contains a → ¬c.stateMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  readableAligned : ∀ a, c.readable a 8 → a.toNat % 8 = 0
  requestApart : ∀ a, c.owned a → ∀ b, c.requestMem.Contains b → p.physical b ≠ p.physical a
  counters : ∀ x ∈ c.q.rows, ∀ a, (c.inner x).owned a → c.stateMem.Contains a
  header : Header (loadWord p s) c.request c.q
  slots : Peers (half p s) (first c.request) c.q.rows
  rows : RowsAt c p s (first c.request) c.q.rows (started c p s) (controls s)
  bodyEven : (c.base+2064).toNat % 2 = 0
  extent : c.base.toNat + 2064 + 104 + 344 ≤ 2^64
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
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a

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

def initial (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+8,8))]

def initTrace (c : Call) : List Observation :=
  [event c.base 3 (some (c.request,8)),
   event c.base 4 (some (c.request+8,8)),
   event c.base 5,
   event c.base 6 (some (c.frame+48,8)),
   event c.base 7,
   event c.base 8 (some (c.frame+56,8))]

def invoke (c : Call) (a : Address) : List Observation :=
  [event c.base 9,
   event c.base 10 (some (a,2)),
   event c.base 11,
   event c.base 12,
   event c.base 13 (some (c.frame+24,8)),
   event c.base 14 (some (c.frame+32,8)),
   event c.base 15 (some (c.frame+40,8)),
   event c.base 16 (some (c.frame+8,8)),
   event c.base 17,
   event c.base 18]

def resumeTrace (c : Call) : List Observation :=
  [event c.base 19 (some (c.frame+24,8)),
   event c.base 20 (some (c.frame+32,8)),
   event c.base 21]

def epilogue (c : Call) : List Observation :=
  [event c.base 9,
   event c.base 22,
   event c.base 23 (some (c.frame,8)),
   event c.base 24,
   event c.base 25]


def schedule (c : Call) : Address → List Delivery → List Observation
  | _, [] => epilogue c
  | a, x::xs => invoke c a ++ ScoreInvalid.RISCV64.visits (c.inner x) ++ resumeTrace c ++
    schedule c (a+2) xs

def events (c : Call) := initial c ++ initTrace c ++ schedule c (first c.request) c.q.rows

def Loop (c : Call) (p : Mapping) :
    Address → List Delivery → Machine → List Trace → Machine → Prop
  | _, [], t, es, u => es = [] ∧ Segment c.base c.caller t (epilogue c) u
  | a, x::xs, t, es, u => ∃ v y z path tail, es = path::tail ∧
    Segment c.base c.caller t (invoke c a) v ∧ ScoreInvalid.RISCV64.Run (c.inner x) p v path y ∧
    Segment c.base c.caller y (resumeTrace c) z ∧ Loop c p (a+2) xs z tail u

def Run (c : Call) (p : Mapping) (s : Machine) (paths : List Trace) (t : Machine) :=
  ∃ v w, Segment c.base c.caller s (initial c) v ∧ Segment c.base c.caller v (initTrace c) w ∧
    Loop c p (first c.request) c.q.rows w paths t

end Libp2p.ScoreRejected.RISCV64
