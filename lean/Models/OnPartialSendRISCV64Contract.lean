import Requirements.GSSendPartialRISCV64Equal
import Requirements.TopicFindRISCV64Equal
import Models.OnPartialSendRISCV64
import Requirements.OnPartialSend
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  request : Address
  payload : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .PC | .x1 | .x2 | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-80
def Call.localMem (c : Call) : Region := ⟨c.frame,80⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.key.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,296⟩
def Call.buffers (c : Call) : Region := ⟨c.request+296,304⟩
def Call.eventMem (c : Call) : Region := ⟨c.payload,c.q.extent⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ c.eventMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨
  a = c.frame+48 ∨ a = c.frame+56 ∨ a = c.frame+64 ∨ a = c.frame+72
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ a = descriptor c.request c.q + 40
def Call.extra (c : Call) : Region := ⟨c.frame-64,64⟩
def Call.scratch (c : Call) (a : Address) := c.localMem.Contains a ∨ c.extra.Contains a
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.extra.Contains a ∨ c.buffers.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 40 ≤ i ∧ i < 80 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request+272 ∨ a = c.request+280 ∨ a = c.request+288 ∨
    a = c.state+1216 ∨ a = c.state+1336 ∨ a = c.state+1328 ∨
    (index c.q < c.q.peers.count ∧ a = peerAddr c.state c.q) ∨
    (index c.q < c.q.peers.count ∧ a = peerAddr c.state c.q+72) ∨
    a = c.state+1352 ∨ a = c.state+1360 ∨
    (connected c.q ∧ found c.q ∧ a = topicAddr c.state c.q))
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p (storeWord p s c.frame c.caller)
    (c.frame+16) c.state) (c.frame+24) c.request) (c.frame+32) c.payload
def indexed (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (spills c p s) (c.frame+40) (peer c.q)
def cached (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (indexed c p s) (c.frame+56) (slotOffset c.q)
def located (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (cached c p s) (c.frame+48) (topic c.q)
def ready (c : Call) (p : Mapping) (s : Machine) :=
  if msg c.q = 0 then cached c p s else located c p s
def submitted (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (ready c p s) (descriptor c.request c.q+40) (slotOffset c.q)
def sendCall (c : Call) (f : Bool) : GSSendPartial.RISCV64.Call :=
  ⟨c.base+22064,c.state,c.request+offset f,c.payload,c.frame,c.base+240,packet c.q f⟩
def Args (c : Call) (t : Machine) (pc lr y : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some c.state ∧ t.regs.get? .x11 = some y
def FindEntry (c : Call) (p : Mapping) (x : Machine) :=
  TopicFind.RISCV64.Boundary p x (c.base-16816) c.state c.request (c.frame+48) (c.base+128) c.q.key

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  payloadPtr : s.regs.get? .x12 = some c.payload
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 144 ≤ c.stack.toNat
  extraValid : c.extra.Valid
  extraApart : ∀ a, c.extra.Contains a → ¬c.stateMem.Contains a
  stateValid : c.stateMem.Valid
  bufferValid : c.buffers.Valid
  eventValid : c.eventMem.Valid
  payloadAligned : c.payload.toNat % 8 = 0
  requestBound : c.request.toNat + 600 ≤ 2^64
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
  findEven : (c.base-16816).toNat % 2 = 0
  sendEven : (c.base+22064).toNat % 2 = 0
  inputs : Inputs (loadWord p s) c.state c.request c.q
  findEntry : approved c.q → msg c.q ≠ 0 → ∀ t, Stable p s t →
    Args c t (c.base-16816) (c.base+128) c.request → t.regs.get? .x12 = some (c.frame+48) →
    t.mem = (cached c p s).mem → FindEntry c p t
  sendSpace : ∀ f, selection c.q = some f → ∀ x, (sendCall c f).full x → c.edits x
  sendEntry : ∀ f, selection c.q = some f → ∀ t, Stable p s t →
    Args c t (c.base+22064) (c.base+240) (c.request+offset f) → t.regs.get? .x12 = some c.payload →
    t.mem = (submitted c p s).mem → GSSendPartial.RISCV64.Boundary (sendCall c f) p t

def event (base : Address) (i : Fin 64) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 4 (some (c.frame+32,8)),
   event c.base 5 (some (c.state+1216,8)),
   event c.base 6]

def lookupPath (c : Call) : List Observation :=
  [event c.base 7 (some (c.request+272,8)),
   event c.base 8,
   event c.base 9,
   event c.base 10 (some (c.state+1336,8)),
   event c.base 11]

def checkPath (c : Call) : List Observation :=
  [event c.base 12,
   event c.base 13,
   event c.base 14 (some (c.state+1328,8)),
   event c.base 15,
   event c.base 16,
   event c.base 17 (some (peerAddr c.state c.q,8)),
   event c.base 18,
   event c.base 19,
   event c.base 20,
   event c.base 21,
   event c.base 22]

def flagsPath (c : Call) : List Observation :=
  [event c.base 23 (some (peerAddr c.state c.q+72,8)),
   event c.base 24,
   event c.base 25]

def cachePath (c : Call) : List Observation :=
  [event c.base 26 (some (c.frame+40,8)),
   event c.base 27 (some (c.frame+56,8)),
   event c.base 28 (some (c.request+280,8)),
   event c.base 29]

def findPath (c : Call) : List Observation :=
  [event c.base 30,
   event c.base 31]

def inspectPath (c : Call) : List Observation :=
  [event c.base 32 (some (c.frame+48,8)),
   event c.base 33,
   event c.base 34]

def subscriptionPath (c : Call) : List Observation :=
  [event c.base 35 (some (c.frame+16,8)),
   event c.base 36 (some (c.frame+40,8)),
   event c.base 37 (some (c.state+1352,8)),
   event c.base 38,
   event c.base 39,
   event c.base 40,
   event c.base 41,
   event c.base 42 (some (c.state+1360,8)),
   event c.base 43,
   event c.base 44,
   event c.base 45 (some (topicAddr c.state c.q,8)),
   event c.base 46,
   event c.base 47]

def fullPath (c : Call) : List Observation :=
  [event c.base 48 (some (c.frame+24,8)),
   event c.base 49,
   event c.base 50]

def metadataPath (c : Call) : List Observation :=
  [event c.base 51 (some (c.frame+24,8)),
   event c.base 52 (some (c.request+288,8)),
   event c.base 53]

def shortPath (c : Call) : List Observation :=
  [event c.base 54]

def sendPath (c : Call) : List Observation :=
  [event c.base 55 (some (c.frame+56,8)),
   event c.base 56 (some (descriptor c.request c.q+40,8)),
   event c.base 57 (some (c.frame+16,8)),
   event c.base 58 (some (c.frame+32,8)),
   event c.base 59]

def exitPath (c : Call) : List Observation :=
  [event c.base 60,
   event c.base 61 (some (c.frame,8)),
   event c.base 62,
   event c.base 63]

inductive Block where
  | code (xs : List Observation)
  | find
  | transmit (full : Bool)

inductive Record where
  | code (xs : List Observation)
  | find (xs : List TopicFind.RISCV64.Observation)
  | transmit (xs : List Observation)

def Piece (c : Call) (p : Mapping) (u v : Machine) : Block → Record → Prop
  | .code path, recd => Segment c.base c.caller u path v ∧ recd = .code path
  | .find, recd => FindEntry c p u ∧
      TopicFind.RISCV64.Run u v (c.base-16816) c.state c.request (c.frame+48) (c.base+128) c.q.key ∧
      recd = .find (TopicFind.RISCV64.publicTrace (c.base-16816) c.state c.request (c.frame+48) c.q.key)
  | .transmit f, recd => selection c.q = some f ∧ GSSendPartial.RISCV64.Boundary (sendCall c f) p u ∧
      GSSendPartial.RISCV64.Run (sendCall c f) p u v ∧
      recd = .transmit (GSSendPartial.RISCV64.events (sendCall c f))

def Chain (c : Call) (p : Mapping) (u v : Machine) : List Block → List Record → Prop
  | [], rs => u = v ∧ rs = []
  | k::ks, rs => ∃ t x xs, Piece c p u t k x ∧ rs = x::xs ∧ Chain c p t v ks xs

def finish (c : Call) : List Block := [.code (exitPath c)]
def launch (c : Call) (full : Bool) : List Block := .code (sendPath c) :: .transmit full :: finish c
def fallback (c : Call) : List Block := .code (metadataPath c) ::
  if metaLen c.q = 0 then finish c else .code (shortPath c) :: launch c false
def subscribedPath (c : Call) : List Block := .code (subscriptionPath c) ::
  if wants c.q then .code (fullPath c) :: launch c true else fallback c
def searched (c : Call) : List Block := .code (findPath c) :: .find :: .code (inspectPath c) ::
  if found c.q then subscribedPath c else fallback c
def eligible (c : Call) : List Block := .code (cachePath c) ::
  if msg c.q = 0 then fallback c else searched c
def negotiatedPath (c : Call) : List Block := .code (flagsPath c) ::
  if negotiated c.q then eligible c else finish c
def checked (c : Call) : List Block := .code (checkPath c) ::
  if connected c.q then negotiatedPath c else finish c
def validate (c : Call) : List Block := .code (lookupPath c) ::
  if index c.q < c.q.peers.count then checked c else finish c
def route (c : Call) : List Block := .code (startPath c) ::
  if c.q.enabled = 0 then finish c else validate c

def Run (c : Call) (p : Mapping) (s t : Machine) (rs : List Record) :=
  Chain c p s t (route c) rs



def Matches (c : Call) (p : Mapping) (s t : Machine) :=
  reference (∀ a : Address, (∀ x, c.localMem.Contains x → a ≠ p.physical x) →
      t.mem[a.toNat]? = s.mem[a.toNat]?)
    (fun f req => ∃ u, Args c u (sendCall c f).base (c.base+240) (c.request+offset f) ∧
      u.regs.get? .x12 = some c.payload ∧ u.mem = (submitted c p s).mem ∧
      t.mem = (GSSendPartial.RISCV64.result (sendCall c f) p u).mem ∧ GSSendPartial.Outcome req) c.q

end Libp2p.OnPartialSend.RISCV64
