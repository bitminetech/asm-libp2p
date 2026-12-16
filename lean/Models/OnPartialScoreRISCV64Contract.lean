import Requirements.ScoreDeliveryRISCV64Equal
import Requirements.TopicFindRISCV64Equal
import Requirements.ScoreInvalidRISCV64Equal
import Models.OnPartialScoreRISCV64
import Requirements.OnPartialScore
noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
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
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.key.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,288⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨
  a = c.frame+48 ∨ a = c.frame+56 ∨ a = c.frame+64 ∨ a = c.frame+72
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ ∃ i, (i % 8 = 0 ∧ i+8 ≤ c.q.key.extent) ∧ a = c.state+word i
def Call.extra (c : Call) : Region := ⟨c.frame-64,64⟩
def Call.scratch (c : Call) (a : Address) := c.localMem.Contains a ∨ c.extra.Contains a
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.extra.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 40 ≤ i ∧ i < 80 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request+272 ∨ a = c.request+280 ∨
    a = c.state+1336 ∨ a = c.state+1328 ∨ (index c.q < c.q.peers.count ∧ a = peerAddr c.state c.q))
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p s c.frame c.caller)
    (c.frame+16) c.state) (c.frame+24) c.request
def indexed (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (spills c p s) (c.frame+40) (peer c.q)
def located (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (indexed c p s) (c.frame+48) (topic c.q)
def buffered (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (located c p s) (c.frame+56) 1
def deliveryCall (c : Call) : ScoreDelivery.RISCV64.Call :=
  ⟨c.base-10256,c.state,c.frame+40,c.frame,c.base+136,delivery c.q⟩
def invalidCall (c : Call) : ScoreInvalid.RISCV64.Call :=
  ⟨c.base+1440,c.state,c.frame+40,c.frame,c.base+144,reject c.q⟩
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference .riscv64 (storeWord p) c.state c.q s
def Args (c : Call) (t : Machine) (pc lr y : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some c.state ∧ t.regs.get? .x11 = some y
def FindEntry (c : Call) (p : Mapping) (x : Machine) :=
  TopicFind.RISCV64.Boundary p x (c.base-32016) c.state c.request (c.frame+48) (c.base+92) c.q.key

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
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  dataApart : ∀ a, c.localMem.Contains a → ∀ b, c.stateMem.Contains b → p.physical b ≠ p.physical a
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  reserved : ∀ a, c.localMem.Contains a → ¬c.edits a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  findEven : (c.base-32016).toNat % 2 = 0
  deliveryEven : (c.base-10256).toNat % 2 = 0
  invalidEven : (c.base+1440).toNat % 2 = 0
  inputs : Inputs (loadWord p s) c.state c.request c.q
  findEntry : connected c.q → ∀ t, Stable p s t → controls t = controls s → Initialized t →
    Args c t (c.base-32016) (c.base+92) c.request → t.regs.get? .x12 = some (c.frame+48) →
    t.mem = (indexed c p s).mem → FindEntry c p t
  acceptEntry : connected c.q → found c.q → accept c.q → ScoreDelivery.Valid (delivery c.q) →
    ∀ t, Stable p s t → controls t = controls s → Initialized t →
    Args c t (c.base-10256) (c.base+136) (c.frame+40) →
    t.mem = (buffered c p s).mem → ScoreDelivery.RISCV64.Boundary (deliveryCall c) p t
  rejectEntry : connected c.q → found c.q → ¬accept c.q → ScoreInvalid.Valid (reject c.q) →
    ∀ t, Stable p s t → controls t = controls s → Initialized t →
    Args c t (c.base+1440) (c.base+144) (c.frame+40) →
    t.mem = (buffered c p s).mem → ScoreInvalid.RISCV64.Boundary (invalidCall c) p t

def event (base : Address) (i : Fin 40) (data : Option (Address × Nat) := none) : Observation :=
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

def startPath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.request+272,8)),
   event c.base 5,
   event c.base 6,
   event c.base 7 (some (c.state+1336,8)),
   event c.base 8]
def checkPath (c : Call) : List Observation :=
  [event c.base 9,
   event c.base 10,
   event c.base 11 (some (c.state+1328,8)),
   event c.base 12,
   event c.base 13,
   event c.base 14 (some (peerAddr c.state c.q,8)),
   event c.base 15,
   event c.base 16,
   event c.base 17,
   event c.base 18,
   event c.base 19]
def findPath (c : Call) : List Observation :=
  [event c.base 20 (some (c.frame+40,8)),
   event c.base 21,
   event c.base 22]
def inspectPath (c : Call) : List Observation :=
  [event c.base 23 (some (c.frame+48,8)),
   event c.base 24,
   event c.base 25]
def preparePath (c : Call) : List Observation :=
  [event c.base 26 (some (c.frame+16,8)),
   event c.base 27 (some (c.frame+24,8)),
   event c.base 28 (some (c.request+280,8)),
   event c.base 29,
   event c.base 30 (some (c.frame+56,8)),
   event c.base 31,
   event c.base 32]
def deliverPath (c : Call) : List Observation :=
  [event c.base 33]
def resumePath (c : Call) : List Observation :=
  [event c.base 34]
def invalidPath (c : Call) : List Observation :=
  [event c.base 35]
def exitPath (c : Call) : List Observation :=
  [event c.base 36,
   event c.base 37 (some (c.frame,8)),
   event c.base 38,
   event c.base 39]

inductive Block where
  | code (xs : List Observation)
  | find
  | deliver
  | invalid

abbrev Trace := ScoreDelivery.RISCV64.Trace
inductive Record where
  | code (xs : List Observation)
  | find (xs : List TopicFind.RISCV64.Observation)
  | deliver (path : List Observation) (xs ys : Trace)
  | invalid (path : List Observation) (xs : Trace)

def Piece (c : Call) (p : Mapping) (u v : Machine) : Block → Record → Prop
  | .code path, recd => Segment c.base c.caller u path v ∧ recd = .code path
  | .find, recd => FindEntry c p u ∧
      TopicFind.RISCV64.Run u v (c.base-32016) c.state c.request (c.frame+48) (c.base+92) c.q.key ∧
      recd = .find (TopicFind.RISCV64.publicTrace (c.base-32016) c.state c.request (c.frame+48) c.q.key)
  | .deliver, recd => connected c.q ∧ found c.q ∧ accept c.q ∧ ScoreDelivery.RISCV64.Boundary (deliveryCall c) p u ∧
      ∃ xs ys, ScoreDelivery.RISCV64.Run (deliveryCall c) p u xs ys v ∧
        recd = .deliver (ScoreDelivery.RISCV64.events (deliveryCall c)) xs ys
  | .invalid, recd => connected c.q ∧ found c.q ∧ ¬accept c.q ∧ ScoreInvalid.RISCV64.Boundary (invalidCall c) p u ∧
      ∃ xs, ScoreInvalid.RISCV64.Run (invalidCall c) p u xs v ∧
        recd = .invalid (ScoreInvalid.RISCV64.visits (invalidCall c)) xs

def Chain (c : Call) (p : Mapping) (u v : Machine) : List Block → List Record → Prop
  | [], rs => u = v ∧ rs = []
  | k::ks, rs => ∃ t x xs, Piece c p u t k x ∧ rs = x::xs ∧ Chain c p t v ks xs

def finish (c : Call) : List Block := [.code (exitPath c)]
def scored (c : Call) : List Block := .code (preparePath c) ::
  if accept c.q then .code (deliverPath c) :: .deliver :: .code (resumePath c) :: finish c
  else .code (invalidPath c) :: .invalid :: finish c
def searched (c : Call) : List Block := .code (findPath c) :: .find :: .code (inspectPath c) ::
  if found c.q then scored c else finish c
def checked (c : Call) : List Block := .code (checkPath c) ::
  if connected c.q then searched c else finish c
def route (c : Call) : List Block := .code (startPath c) ::
  if index c.q < c.q.peers.count then checked c else finish c


def Run (c : Call) (p : Mapping) (s t : Machine) (rs : List Record) :=
  Chain c p s t (route c) rs



def nextFlags (c : Call) (s : Machine) :=
  if connected c.q ∧ found c.q then
    if accept c.q then ScoreDelivery.RISCV64.finalFlags (deliveryCall c) s
    else if ScoreInvalid.active (reject c.q) then
      ScoreDelivery.RISCV64.raised (controls s)
        (BehaviourPenalty.RISCV64.raisedFlags (ScoreInvalid.increment .riscv64 (reject c.q)).2)
    else controls s
  else controls s

end Libp2p.OnPartialScore.RISCV64
