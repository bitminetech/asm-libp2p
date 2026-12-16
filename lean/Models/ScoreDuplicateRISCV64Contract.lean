import Requirements.ScoreDeliveryRISCV64Equal
import Requirements.MsPutRISCV64Equal
import Requirements.ScoreInvalidRISCV64Equal
import Models.ScoreDuplicateRISCV64
import Requirements.ScoreDuplicate
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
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

abbrev controls := ScoreDelivery.RISCV64.controls
abbrev Initialized := ScoreInvalid.RISCV64.Initialized



def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-80
def Call.localMem (c : Call) : Region := ⟨c.frame,80⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,40⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨
  a = c.frame+48 ∨ a = c.frame+56 ∨ a = c.frame+64 ∨ a = c.frame+72
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ ∃ i, (i % 8 = 0 ∧ i+8 ≤ c.q.extent) ∧ a = c.state+word i
def Call.extra (c : Call) : Region := ⟨c.frame-64,64⟩
def Call.scratch (c : Call) (a : Address) := c.localMem.Contains a ∨ c.extra.Contains a
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.extra.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 40 ≤ i ∧ i < 80 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ (∃ i, i+8 ≤ 40 ∧ a = c.request+word i) ∨
    (∃ i, i+8 ≤ c.q.extent ∧ a = c.state+word i))
def Call.slotByte (c : Call) (a : Word) :=
  c.q.entries.length < 12 ∧ (a = slot c.state c.q ∨ a = slot c.state c.q+1)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a) ∨ (n = 1 ∧ c.slotByte a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller)
    (c.frame+16) c.state) (c.frame+24) c.request
def indexed (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (spills c p s) (c.frame+40) (word c.q.peer)
def located (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (indexed c p s) (c.frame+48) (word c.q.topic)
def buffered (v : Word) (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (located c p s) (c.frame+56) v
def deliveryCall (c : Call) : ScoreDelivery.RISCV64.Call :=
  ⟨c.base-416,c.state,c.frame+40,c.frame,c.base+128,delivery c.q⟩
def invalidCall (c : Call) : ScoreInvalid.RISCV64.Call :=
  ⟨c.base+11280,c.state,c.frame+40,c.frame,c.base+156,reject c.q⟩
def half (p : Mapping) (s : Machine) (a : Word) (v : BitVec 16) :=
  MsPut.RISCV64.writeByte p (MsPut.RISCV64.writeByte p s a (v.setWidth 8)) (a+1) ((v >>> 8).setWidth 8)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference .riscv64 (storeWord p) (half p) c.state c.q s
def Args (c : Call) (t : Machine) (pc lr y : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some c.state ∧ t.regs.get? .x11 = some y

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  gprs : Initialized s
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 144 ≤ c.stack.toNat
  extraValid : c.extra.Valid
  extraApart : ∀ a, c.extra.Contains a → ¬c.stateMem.Contains a
  stateValid : c.stateMem.Valid
  requestValid : c.requestMem.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.stateMem.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  requestAligned : c.request.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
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
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  writeByte : ∀ t, Stable p s t → ∀ a, c.slotByte a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  dataApart : ∀ a, c.localMem.Contains a → ∀ b, c.stateMem.Contains b → p.physical b ≠ p.physical a
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  reserved : ∀ a, c.localMem.Contains a → ¬c.edits a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  deliveryEven : (c.base-416).toNat % 2 = 0
  invalidEven : (c.base+11280).toNat % 2 = 0
  inputs : Inputs (loadWord p s) c.state c.request c.q
  acceptEntry : accept c.q → ScoreDelivery.Valid (delivery c.q) →
    ∀ t, Stable p s t → controls t = controls s → Initialized t →
    Args c t (c.base-416) (c.base+128) (c.frame+40) →
    t.mem = (buffered 0 c p s).mem → ScoreDelivery.RISCV64.Boundary (deliveryCall c) p t
  rejectEntry : penalize c.q → ScoreInvalid.Valid (reject c.q) →
    ∀ t, Stable p s t → controls t = controls s → Initialized t →
    Args c t (c.base+11280) (c.base+156) (c.frame+40) →
    t.mem = (buffered 1 c p s).mem → ScoreInvalid.RISCV64.Boundary (invalidCall c) p t

def event (base : Address) (i : Fin 58) (data : Option (Address × Nat) := none) : Observation :=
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

def beginPath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.request+24,8)),
   event c.base 5]
def readPath (c : Call) : List Observation :=
  [event c.base 6 (some (seenAddr c.state c.q+48,8)),
   event c.base 7 (some (c.request,8)),
   event c.base 8 (some (seenAddr c.state c.q+64,8)),
   event c.base 9]
def checkPath (c : Call) : List Observation :=
  [event c.base 10,
   event c.base 11,
   event c.base 12,
   event c.base 13]
def statusPath (c : Call) : List Observation :=
  [event c.base 14,
   event c.base 15]
def windowPath (c : Call) : List Observation :=
  [event c.base 16,
   event c.base 17,
   event c.base 18 (some (c.state+1344,8)),
   event c.base 19,
   event c.base 20,
   event c.base 21 (some (topicAddr c.state c.q+416,8)),
   event c.base 22 (some (c.request+32,8)),
   event c.base 23 (some (seenAddr c.state c.q+56,8)),
   event c.base 24,
   event c.base 25]
def preparePath (c : Call) : List Observation :=
  [event c.base 26 (some (c.frame+40,8)),
   event c.base 27 (some (c.frame+48,8)),
   event c.base 28,
   event c.base 29 (some (c.frame+56,8)),
   event c.base 30]
def deliverPath (c : Call) : List Observation :=
  [event c.base 31]
def resumePath (c : Call) : List Observation :=
  [event c.base 32]
def penaltyPath (c : Call) : List Observation :=
  [event c.base 33 (some (c.frame+40,8)),
   event c.base 34 (some (c.frame+48,8)),
   event c.base 35,
   event c.base 36 (some (c.frame+56,8)),
   event c.base 37]
def invalidPath (c : Call) : List Observation :=
  [event c.base 38]
def skipPath (c : Call) : List Observation :=
  [event c.base 39]
def pendingPath (c : Call) : List Observation :=
  [event c.base 40 (some (c.request+16,8)),
   event c.base 41]
def capacityPath (c : Call) : List Observation :=
  [event c.base 42 (some (c.request+8,8)),
   event c.base 43,
   event c.base 44]
def appendPath (c : Call) : List Observation :=
  [event c.base 45,
   event c.base 46,
   event c.base 47 (some (slot c.state c.q,1)),
   event c.base 48,
   event c.base 49 (some (slot c.state c.q+1,1)),
   event c.base 50,
   event c.base 51,
   event c.base 52,
   event c.base 53 (some (seenAddr c.state c.q+64,8))]
def exitPath (c : Call) : List Observation :=
  [event c.base 54,
   event c.base 55 (some (c.frame,8)),
   event c.base 56,
   event c.base 57]

inductive Block where
  | code (xs : List Observation)
  | deliver
  | invalid

abbrev Trace := ScoreDelivery.RISCV64.Trace
inductive Record where
  | code (xs : List Observation)
  | deliver (path : List Observation) (xs ys : Trace)
  | invalid (path : List Observation) (xs : Trace)

def Piece (c : Call) (p : Mapping) (u v : Machine) : Block → Record → Prop
  | .code path, recd => Segment c.base c.caller u path v ∧ recd = .code path
  | .deliver, recd => accept c.q ∧ ScoreDelivery.RISCV64.Boundary (deliveryCall c) p u ∧
      ∃ xs ys, ScoreDelivery.RISCV64.Run (deliveryCall c) p u xs ys v ∧
        recd = .deliver (ScoreDelivery.RISCV64.events (deliveryCall c)) xs ys
  | .invalid, recd => penalize c.q ∧ ScoreInvalid.RISCV64.Boundary (invalidCall c) p u ∧
      ∃ xs, ScoreInvalid.RISCV64.Run (invalidCall c) p u xs v ∧
        recd = .invalid (ScoreInvalid.RISCV64.visits (invalidCall c)) xs

def Chain (c : Call) (p : Mapping) (u v : Machine) : List Block → List Record → Prop
  | [], rs => u = v ∧ rs = []
  | k::ks, rs => ∃ t x xs, Piece c p u t k x ∧ rs = x::xs ∧ Chain c p t v ks xs

def finish (c : Call) : List Block := [.code (exitPath c)]
def delivered (c : Call) : List Block := [.code (preparePath c),.code (deliverPath c),.deliver,.code (resumePath c),.code (exitPath c)]
def rejectedPath (c : Call) : List Block := [.code (penaltyPath c),.code (invalidPath c),.invalid,.code (skipPath c),.code (exitPath c)]
def timed (c : Call) : List Block := .code (windowPath c) ::
  if c.q.now - c.q.validated ≤ c.q.window then delivered c else finish c
def judged (c : Call) : List Block := .code (checkPath c) ::
  if c.q.status = 2 then rejectedPath c else .code (statusPath c) ::
    if c.q.status = 1 then timed c else finish c
def remember (c : Call) : List Block := .code (pendingPath c) ::
  if member c.q = 0 then .code (capacityPath c) ::
    (if c.q.entries.length < 12 then .code (appendPath c) :: finish c else finish c)
  else finish c
def route (c : Call) : List Block := .code (beginPath c) :: .code (readPath c) ::
  if c.q.status = 0 then remember c else judged c

def Run (c : Call) (p : Mapping) (s t : Machine) (rs : List Record) :=
  Chain c p s t (route c) rs



def nextFlags (c : Call) (s : Machine) :=
  if accept c.q ∨ penalize c.q then
    if accept c.q then ScoreDelivery.RISCV64.finalFlags (deliveryCall c) s
    else if ScoreInvalid.active (reject c.q) then
      ScoreDelivery.RISCV64.raised (controls s)
        (BehaviourPenalty.RISCV64.raisedFlags (ScoreInvalid.increment .riscv64 (reject c.q)).2)
    else controls s
  else controls s

end Libp2p.ScoreDuplicate.RISCV64
