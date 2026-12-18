import Requirements.StreamRISCV64Equal
import Requirements.StreamAbortRISCV64Equal
import Requirements.QConnOfRISCV64Equal
import Requirements.StreamNewRISCV64Equal
import Requirements.QResetRISCV64Equal
import Requirements.QStreamBindRISCV64Equal
import Models.QOpenedRISCV64
import Requirements.QOpened
noncomputable section
namespace Libp2p.QOpened.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  request : Address
  actions : Address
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
def Call.frame (c : Call) := c.stack-128
def Call.localMem (c : Call) : Region := ⟨c.frame,128⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,40⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,c.q.capacity⟩
def Call.nested (c : Call) : Region := ⟨c.frame-1280,1280⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  ∃ i, i % 8 = 0 ∧ i+8 ≤ 128 ∧ a = c.frame+word i
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ (∃ i, i % 8 = 0 ∧ i+8 ≤ c.q.capacity ∧ a = c.actions+word i) ∨ ∃ i, (i % 8 = 0 ∧ i+8 ≤ c.q.extent) ∧ a = c.state+word i
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.actionMem.Contains a ∨ c.nested.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 40 ≤ i ∧ i < 128 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request ∨ a = c.request+8 ∨ a = c.request+16 ∨ a = c.request+24 ∨ a = c.request+32)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

local instance placedStream : Stream.RISCV64.Placement := streamPlacement
local instance placedReset : QReset.RISCV64.Placement := qResetPlacement

def Call.lookup (c : Call) : Stream.RISCV64.Call :=
  ⟨c.base-59648,c.state,c.frame+56,c.frame+48,c.frame,c.base+64,c.q.extent,c.q.streams⟩
def Call.cancel (c : Call) : StreamAbort.RISCV64.Call :=
  ⟨c.base-35168,c.state,c.frame+48,c.actions,c.frame,c.base+168,c.q.abort⟩
def Call.resolve (c : Call) : QConnOf.RISCV64.Call :=
  ⟨c.base-1424,c.state,c.request+24,c.frame+72,c.base+184,c.q.lookup⟩
def Call.create (c : Call) : StreamNew.RISCV64.Call :=
  ⟨c.base-32880,c.state,c.frame+72,c.frame+48,c.frame,c.base+248,c.q.create⟩
def Call.reject (c : Call) : QReset.RISCV64.Call :=
  ⟨c.base-1632,c.state+word c.q.events,c.frame+40,c.frame,c.base+288,reset c.q⟩
def Call.bind (c : Call) : QStreamBind.RISCV64.Call :=
  ⟨c.base-1184,c.state,c.frame+40,c.base+304,c.q.binding⟩

def spills (c : Call) (p : Mapping) (s : Machine) :=
  let m := storeWord p s (c.frame+8) c.caller
  let m := storeWord p m (c.frame+16) c.state
  let m := storeWord p m (c.frame+24) c.request
  storeWord p m (c.frame+32) c.actions

def saved (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (spills c p s) (c.frame+40) c.q.wire

def lookupMem (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (saved c p s) (c.frame+56) c.q.tag

def resolved (c : Call) (p : Mapping) (s : Machine) :=
  QConnOf.RISCV64.resultState c.resolve p (saved c p s)

def Searched (c : Call) (p : Mapping) (s h : Machine) :=
  if c.q.tag = 0 then h = resolved c p s else
    loadWord p h (c.frame+48) = localSlot c.q ∧
    MplexHeader.RISCV64.Outside p (lookupMem c p s) h [c.lookup.frame,c.lookup.out]

def cancelMem (c : Call) (p : Mapping) (h : Machine) :=
  storeWord p h (c.frame+64) 4

def createMem (c : Call) (p : Mapping) (h : Machine) :=
  storeWord p (storeWord p h (c.frame+80) c.q.wire) (c.frame+88) 0

def createStream (c : Call) (p : Mapping) (m : Machine) (q : StreamNew.Request) :=
  StreamNew.RISCV64.result {c.create with q := q} p (createMem c p m)

def pending (c : Call) (p : Mapping) (h : Machine) :=
  if decision c.q = .create then createStream c p h c.q.create else h

def result (c : Call) (p : Mapping) (h : Machine) :=
  reference (createStream c p)
    (fun m q => QStreamBind.RISCV64.resultState {c.bind with binding := q} p m)
    (fun m q => StreamAbort.RISCV64.result {c.cancel with q := q} p (cancelMem c p m))
    (fun m q => QReset.RISCV64.result {c.reject with request := q} p m) c.q h

def Matches (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ h, Searched c p s h ∧ t.mem = (result c p h).mem

def Args (c : Call) (t : Machine) (pc lr first key : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some first ∧ t.regs.get? .x11 = some key

def lookupArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.lookup.base (c.base+64) c.state (c.frame+56) ∧
  t.regs.get? .x12 = some (c.frame+48) ∧ t.mem = (lookupMem c p s).mem

def cancelArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.cancel.base (c.base+168) c.state (c.frame+48) ∧
  t.regs.get? .x12 = some (c.actions) ∧ t.mem = (cancelMem c p s).mem

def resolveArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.resolve.base (c.base+184) c.state (c.request+24) ∧
  t.regs.get? .x12 = some (c.frame+72) ∧ t.mem = (saved c p s).mem

def createArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.create.base (c.base+248) c.state (c.frame+72) ∧
  t.regs.get? .x12 = some (c.frame+48) ∧ t.mem = (createMem c p s).mem

def rejectArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.reject.base (c.base+288) (c.state+word c.q.events) (c.frame+40) ∧
  t.mem = (pending c p s).mem

def bindArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.bind.base (c.base+304) c.state (c.frame+40) ∧
  t.mem = (pending c p s).mem

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x11 = some c.state
  requestPtr : s.regs.get? .x10 = some c.request
  actionPtr : s.regs.get? .x12 = some c.actions
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 1408 ≤ c.stack.toNat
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
  actionValid : c.actionMem.Valid
  actionAligned : c.actions.toNat % 8 = 0
  separate : ∀ a, c.actionMem.Contains a → ¬c.stateMem.Contains a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  lookupEven : (c.base-59648).toNat % 2 = 0
  cancelEven : (c.base-35168).toNat % 2 = 0
  resolveEven : (c.base-1424).toNat % 2 = 0
  createEven : (c.base-32880).toNat % 2 = 0
  rejectEven : (c.base-1632).toNat % 2 = 0
  bindEven : (c.base-1184).toNat % 2 = 0
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  inputs : Inputs (loadWord p s) c.state c.request c.actions c.q
  nestedValid : c.nested.Valid
  privateStack : ∀ a, c.nested.Contains a → ¬c.stateMem.Contains a
  lookupSpace : ∀ a, c.lookup.frame.Contains a → c.nested.Contains a
  cancelSpace : ∀ a, c.cancel.owned a → c.edits a
  createSpace : ∀ a, c.create.owned a → c.edits a ∨ (⟨c.frame+48,8⟩ : Region).Contains a
  rejectSpace : ∀ a, QReset.RISCV64.AllowedPhysical c.reject p a → ∃ x, c.edits x ∧ a = p.physical x
  bindSpace : ∀ a, QStreamBind.RISCV64.ByteWritten c.bind p a → ∃ x, c.edits x ∧ a = p.physical x
  lookupEntry : c.q.tag ≠ 0 → ∀ t, Stable p s t → lookupArgs c p s t →
    Stream.RISCV64.Entry c.lookup p t
  cancelEntry : decision c.q = .abort → ∀ h t, Searched c p s h → Stable p s t → cancelArgs c p h t →
    StreamAbort.RISCV64.Boundary c.cancel p t
  resolveEntry : c.q.tag = 0 → ∀ t, Stable p s t → resolveArgs c p s t →
    QConnOf.RISCV64.Entry c.resolve p t
  createEntry : decision c.q = .create → ∀ h t, Searched c p s h → Stable p s t → createArgs c p h t →
    StreamNew.RISCV64.Boundary c.create p t
  rejectEntry : rejects c.q → ∀ h t, Searched c p s h → Stable p s t → rejectArgs c p h t →
    QReset.RISCV64.Entry c.reject p t
  bindEntry : binds c.q → ∀ h t, Searched c p s h → Stable p s t → bindArgs c p h t →
    QStreamBind.RISCV64.Entry c.bind p t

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

def savePath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame+8,8)),
   event c.base 2,
   event c.base 3,
   event c.base 4,
   event c.base 5 (some (c.frame+16,8)),
   event c.base 6 (some (c.frame+24,8)),
   event c.base 7 (some (c.frame+32,8)),
   event c.base 8 (some (c.request+16,8)),
   event c.base 9 (some (c.frame+40,8)),
   event c.base 10 (some (c.request+32,8)),
   event c.base 11]
def findPath (c : Call) : List Observation :=
  [event c.base 12 (some (c.frame+56,8)),
   event c.base 13,
   event c.base 14,
   event c.base 15]
def checkPath (c : Call) : List Observation :=
  [event c.base 16 (some (c.frame+48,8)),
   event c.base 17]
def waitingPath (c : Call) : List Observation :=
  [event c.base 18 (some (c.frame+16,8)),
   event c.base 19,
   event c.base 20 (some (c.state+localSlot c.q+16,8)),
   event c.base 21]
def transportPath (c : Call) : List Observation :=
  [event c.base 22 (some (c.state+localSlot c.q+8,8)),
   event c.base 23,
   event c.base 24,
   event c.base 25 (some (c.state+1296,8)),
   event c.base 26,
   event c.base 27,
   event c.base 28 (some (c.state+ownerOffset c.q+8,8)),
   event c.base 29,
   event c.base 30]
def matchConnPath (c : Call) : List Observation :=
  [event c.base 31 (some (c.state+ownerOffset c.q+1664,8)),
   event c.base 32 (some (c.frame+24,8)),
   event c.base 33 (some (c.request+24,8)),
   event c.base 34]
def kindPath (c : Call) : List Observation :=
  [event c.base 35 (some (c.frame+40,8)),
   event c.base 36]
def cancelPath (c : Call) : List Observation :=
  [event c.base 37,
   event c.base 38 (some (c.frame+64,8)),
   event c.base 39,
   event c.base 40 (some (c.frame+32,8)),
   event c.base 41]
def cancelledPath (c : Call) : List Observation :=
  [event c.base 42]
def resolvePath (c : Call) : List Observation :=
  [event c.base 43,
   event c.base 44,
   event c.base 45]
def foundPath (c : Call) : List Observation :=
  [event c.base 46 (some (c.frame+72,8)),
   event c.base 47]
def inspectPath (c : Call) : List Observation :=
  [event c.base 48 (some (c.frame+16,8)),
   event c.base 49,
   event c.base 50 (some (c.state + inbound c.q,8)),
   event c.base 51,
   event c.base 52,
   event c.base 53]
def wirePath (c : Call) : List Observation :=
  [event c.base 54 (some (c.frame+40,8)),
   event c.base 55]
def createPath (c : Call) : List Observation :=
  [event c.base 56 (some (c.frame+80,8)),
   event c.base 57,
   event c.base 58 (some (c.frame+88,8)),
   event c.base 59,
   event c.base 60,
   event c.base 61]
def madePath (c : Call) : List Observation :=
  [event c.base 62 (some (c.frame+48,8)),
   event c.base 63]
def acceptPath (c : Call) : List Observation :=
  [event c.base 64]
def unwantedPath (c : Call) : List Observation :=
  [event c.base 65 (some (c.frame+40,8)),
   event c.base 66]
def rejectPath (c : Call) : List Observation :=
  [event c.base 67 (some (c.frame+16,8)),
   event c.base 68 (some (c.state+1504,8)),
   event c.base 69,
   event c.base 70,
   event c.base 71]
def rejectedPath (c : Call) : List Observation :=
  [event c.base 72]
def bindPath (c : Call) : List Observation :=
  [event c.base 73 (some (c.frame+16,8)),
   event c.base 74,
   event c.base 75]
def finishPath (c : Call) : List Observation :=
  [event c.base 76,
   event c.base 77 (some (c.frame+8,8)),
   event c.base 78,
   event c.base 79]

inductive Block where
  | code (path : List Observation)
  | lookup | cancel | resolve | create | reject | bind

def Piece (c : Call) (p : Mapping) (u v : Machine) : Block → Prop
  | .code path => Segment c.base c.caller u path v
  | .lookup => Stream.RISCV64.Entry c.lookup p u ∧
      c.lookup.initialWord p u = c.q.tag ∧
      (∀ j, j < c.q.streams.count → loadWord p u (c.state+word (c.q.streams.start+j*368)) =
        c.q.headers (c.q.streams.start+j*368)) ∧
      Stream.RISCV64.Run c.lookup p u v
  | .cancel => StreamAbort.RISCV64.Boundary c.cancel p u ∧
      StreamAbort.RISCV64.Run c.cancel p u v
  | .resolve => QConnOf.RISCV64.Entry c.resolve p u ∧
      QConnOf.RISCV64.Run c.resolve u v
  | .create => StreamNew.RISCV64.Boundary c.create p u ∧
      StreamNew.RISCV64.Run c.create p u v
  | .reject => QReset.RISCV64.Entry c.reject p u ∧
      QReset.RISCV64.Run c.reject u v
  | .bind => QStreamBind.RISCV64.Entry c.bind p u ∧
      QStreamBind.RISCV64.Run c.bind u v

def Chain (c : Call) (p : Mapping) (u v : Machine) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece c p u w k ∧ Chain c p w v ks

def finishRoute (c : Call) : List Block := [.code (finishPath c)]

def bindRoute (c : Call) : List Block := [.code (bindPath c),.bind,.code (finishPath c)]

def rejectRoute (c : Call) : List Block := [.code (rejectPath c),.reject,.code (rejectedPath c),.code (finishPath c)]

def unwantedRoute (c : Call) : List Block :=
  .code (unwantedPath c) :: (if c.q.wire = 0 then finishRoute c else rejectRoute c)

def kindRoute (c : Call) : List Block :=
  .code (kindPath c) :: (if c.q.wire = 0 then [.code (cancelPath c),.cancel,.code (cancelledPath c),.code (finishPath c)] else bindRoute c)

def matchRoute (c : Call) : List Block :=
  .code (matchConnPath c) :: (if c.q.transport ≠ c.q.connection then unwantedRoute c else kindRoute c)

def transportRoute (c : Call) : List Block :=
  .code (transportPath c) :: (if c.q.flags &&& 1024 = 0 then unwantedRoute c else matchRoute c)

def waitingRoute (c : Call) : List Block :=
  .code (waitingPath c) :: (if c.q.existing ≠ 0 then unwantedRoute c else transportRoute c)

def localRoute (c : Call) : List Block :=
  .code (findPath c) :: .lookup :: .code (checkPath c) ::
    (if localSlot c.q = 0 then unwantedRoute c else waitingRoute c)

def createRoute (c : Call) : List Block :=
  .code (createPath c) :: .create :: .code (madePath c) ::
    (if allocated c.q = 0 then unwantedRoute c else .code (acceptPath c) :: bindRoute c)

def wireRoute (c : Call) : List Block :=
  .code (wirePath c) :: (if c.q.wire = 0 then finishRoute c else createRoute c)

def inspectRoute (c : Call) : List Block :=
  .code (inspectPath c) :: (if phase c.q ≠ 6 then unwantedRoute c else wireRoute c)

def inboundRoute (c : Call) : List Block :=
  .code (resolvePath c) :: .resolve :: .code (foundPath c) ::
    (if inbound c.q = 0 then unwantedRoute c else inspectRoute c)

def route (c : Call) : List Block :=
  .code (savePath c) :: (if c.q.tag = 0 then inboundRoute c else localRoute c)

def Run (c : Call) (p : Mapping) (s t : Machine) := Chain c p s t (route c)

end Libp2p.QOpened.RISCV64
