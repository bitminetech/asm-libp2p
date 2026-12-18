import Requirements.PeerRISCV64Equal
import Requirements.HeapAllocRISCV64Equal
import Requirements.CopyRISCV64Equal
import Requirements.StreamOpenRISCV64Equal
import Requirements.ActionReserveRISCV64Equal
import Models.OnOpenStreamRISCV64
import Requirements.OnOpenStream
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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
def Call.requestMem (c : Call) : Region := ⟨c.request,40+bytes c.q⟩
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


local instance placedPeer : Peer.RISCV64.Placement := peerPlacement

def Call.lookup (c : Call) : Peer.RISCV64.Call :=
  ⟨c.base-73632,c.state,c.request+16,c.frame+72,c.frame,c.base+40,c.q.extent,c.q.peers,
    word (Slot.lookup (Peer.slotTable c.q.peers) c.q.headers c.q.handle)⟩
def Call.allocate (c : Call) : HeapAlloc.RISCV64.Call :=
  ⟨c.base-528,c.state,c.frame+80,c.frame+56,c.frame,c.base+144,c.q.heap⟩
def Call.copy (c : Call) := c.base-75472
def Call.jobPtr (c : Call) := c.frame+72
def Call.src (c : Call) := c.request+40
def Call.dst (c : Call) := c.state+allocation c.q
def Call.loans (c : Call) : List Region :=
  [⟨c.jobPtr,48⟩,⟨c.src,bytes c.q⟩,⟨c.dst,bytes c.q⟩]
def Call.attempt (c : Call) : StreamOpen.RISCV64.Call :=
  ⟨c.base+5424,c.state,c.frame+72,c.frame+112,c.frame,c.base+264,c.q.stream⟩
def Call.notify (c : Call) := c.base-74048

def spills (c : Call) (p : Mapping) (s : Machine) :=
  let m := storeWord p s (c.frame+8) c.caller
  let m := storeWord p m (c.frame+16) c.state
  let m := storeWord p m (c.frame+24) c.request
  storeWord p m (c.frame+32) c.actions

def saved (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (spills c p s) (c.frame+40) 6

def Searched (c : Call) (p : Mapping) (s h : Machine) :=
  loadWord p h (c.frame+72) = peer c.q ∧
  MplexHeader.RISCV64.Outside p (saved c p s) h [c.lookup.frame,c.lookup.out]

def connected (c : Call) (p : Mapping) (h : Machine) :=
  storeWord p h (c.frame+48) (conn c.q)

def prepareHeap (c : Call) (p : Mapping) (m : Machine) :=
  let m := storeWord p m (c.frame+40) 4
  let m := storeWord p m (c.frame+64) (word c.q.count)
  storeWord p m (c.frame+80) (word (bytes c.q))

def allocMem (c : Call) (p : Mapping) (h : Machine) :=
  prepareHeap c p (connected c p h)

def allocate (c : Call) (p : Mapping) (h : Machine) :=
  HeapAlloc.RISCV64.result c.allocate p (allocMem c p h)

def copyMem (c : Call) (p : Mapping) (h : Machine) :=
  let m := storeWord p (allocate c p h) (c.frame+88) (word (bytes c.q))
  let m := storeWord p m (c.frame+112) (word (bytes c.q))
  let m := storeWord p m (c.frame+72) 0
  let m := storeWord p m (c.frame+96) 0
  storeWord p m (c.frame+104) 0

def Copied (c : Call) (p : Mapping) (h m : Machine) :=
  Copy.RISCV64.memoryView p m =
    (Copy.runJob (Copy.RISCV64.memoryView p (copyMem c p h)) (copyJob c.q) c.src.toNat c.dst.toNat).2 ∧
  MplexHeader.RISCV64.Outside p (copyMem c p h) m [⟨c.dst,bytes c.q⟩]

def pack (c : Call) (p : Mapping) (q : StreamOpen.Request) (m : Machine) :=
  let m := storeWord p m (c.frame+72) (StreamOpen.conn q)
  let m := storeWord p m (c.frame+80) q.target
  let m := storeWord p m (c.frame+88) q.tag
  let m := storeWord p m (c.frame+96) q.list
  storeWord p m (c.frame+104) q.count

def attempt (c : Call) (p : Mapping) (m : Machine) (q : StreamOpen.Request) :=
  StreamOpen.RISCV64.result c.attempt p (pack c p q m)

def notice (c : Call) (p : Mapping) (m : Machine) :=
  storeWord p (storeWord p m (c.frame+72) 32) (c.frame+80) 12

def reserved (c : Call) (p : Mapping) (m : Machine) :=
  ActionReserve.RISCV64.expected p (notice c p m) c.actions (action c.q)

def report (c : Call) (p : Mapping) (m : Machine) (why : Word) :=
  failure (storeWord p) c.actions c.q why (notice c p m)

def result (c : Call) (p : Mapping) (h m : Machine) :=
  reference (fun a heap => HeapAlloc.expected (storeWord p) c.state (c.frame+56) heap (prepareHeap c p a))
    (fun _ _ => m) (attempt c p) (report c p) c.q
    (if peer c.q = 0 then h else connected c p h)

def Matches (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ h m, Searched c p s h ∧ (selected c.q → Copied c p h m) ∧ t.mem = (result c p h m).mem

def Pending (c : Call) (p : Mapping) (h m : Machine) :=
  if peer c.q = 0 then m = h
  else if phase c.q ≠ 6 then m = connected c p h
  else if allocation c.q = 0 then m = allocate c p h
  else ∃ a, Copied c p h a ∧ m = attempt c p a c.q.stream

def Args (c : Call) (t : Machine) (pc lr first key : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some first ∧ t.regs.get? .x11 = some key

def lookupArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.lookup.base (c.base+40) c.state (c.request+16) ∧
  t.regs.get? .x12 = some (c.frame+72) ∧ t.mem = (saved c p s).mem

def allocateArgs (c : Call) (p : Mapping) (h t : Machine) :=
  Args c t c.allocate.base (c.base+144) c.state (c.frame+80) ∧
  t.regs.get? .x12 = some (c.frame+56) ∧ t.mem = (allocMem c p h).mem

def copyArgs (c : Call) (p : Mapping) (h t : Machine) :=
  Args c t c.copy (c.base+204) c.jobPtr c.src ∧ t.regs.get? .x12 = some c.dst ∧
  t.mem = (copyMem c p h).mem

def attemptArgs (c : Call) (p : Mapping) (m t : Machine) :=
  Args c t c.attempt.base (c.base+264) c.state (c.frame+72) ∧
  t.regs.get? .x12 = some (c.frame+112) ∧ t.mem = (pack c p c.q.stream m).mem

def notifyArgs (c : Call) (p : Mapping) (m t : Machine) :=
  Args c t c.notify (c.base+300) c.actions (c.frame+72) ∧ t.mem = (notice c p m).mem

def CopyEntry (c : Call) (p : Mapping) (t : Machine) :=
  Copy.RISCV64.Entry p c.copy c.jobPtr c.src c.dst (c.base+204) c.loans t

def NotifyEntry (c : Call) (p : Mapping) (t : Machine) :=
  ShellEvent.RISCV64.Boundary p t c.notify c.actions (c.frame+72) (c.base+300) (action c.q)

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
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
  lookupEven : (c.base-73632).toNat % 2 = 0
  allocateEven : (c.base-528).toNat % 2 = 0
  copyEven : (c.base-75472).toNat % 2 = 0
  attemptEven : (c.base+5424).toNat % 2 = 0
  notifyEven : (c.base-74048).toNat % 2 = 0
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  inputs : Inputs (loadWord p s) c.state c.request c.actions c.q
  nestedValid : c.nested.Valid
  checked : Checked (loadWord p s) (p.view s).byteAt c.request c.q
  privateStack : ∀ a, c.nested.Contains a → ¬c.stateMem.Contains a
  lookupEntry : ∀ t, Stable p s t → lookupArgs c p s t → Peer.RISCV64.Entry c.lookup p t
  allocateEntry : online c.q → ∀ h t, Searched c p s h → Stable p s t → allocateArgs c p h t →
    HeapAlloc.RISCV64.Boundary c.allocate p t
  copyEntry : selected c.q → ∀ h t, Searched c p s h → Stable p s t → copyArgs c p h t → CopyEntry c p t
  attemptEntry : selected c.q → ∀ h m t, Searched c p s h → Copied c p h m → Stable p s t →
    attemptArgs c p m t → StreamOpen.RISCV64.Boundary c.attempt p t
  attemptSpace : ∀ a, c.attempt.owned a → c.edits a ∨ (⟨c.frame+112,8⟩ : Region).Contains a
  notifyEntry : failed c.q → ∀ h m t, Searched c p s h → Pending c p h m → Stable p s t →
    notifyArgs c p m t → NotifyEntry c p t

def event (base : Address) (i : Fin 91) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.frame+32,8)),
   event c.base 5,
   event c.base 6 (some (c.frame+40,8)),
   event c.base 7,
   event c.base 8,
   event c.base 9]
def checkPath (c : Call) : List Observation :=
  [event c.base 10 (some (c.frame+72,8)),
   event c.base 11]
def inspectPath (c : Call) : List Observation :=
  [event c.base 12 (some (c.frame+16,8)),
   event c.base 13,
   event c.base 14 (some (c.state+peer c.q+8,8)),
   event c.base 15,
   event c.base 16,
   event c.base 17 (some (c.state+1296,8)),
   event c.base 18,
   event c.base 19 (some (c.frame+48,8)),
   event c.base 20,
   event c.base 21 (some (c.state+conn c.q,8)),
   event c.base 22,
   event c.base 23,
   event c.base 24]
def preparePath (c : Call) : List Observation :=
  [event c.base 25,
   event c.base 26 (some (c.frame+40,8)),
   event c.base 27 (some (c.frame+24,8)),
   event c.base 28 (some (c.request+32,8)),
   event c.base 29 (some (c.frame+64,8)),
   event c.base 30,
   event c.base 31,
   event c.base 32 (some (c.frame+80,8)),
   event c.base 33,
   event c.base 34,
   event c.base 35]
def reservePath (c : Call) : List Observation :=
  [event c.base 36 (some (c.frame+56,8)),
   event c.base 37]
def prepareCopyPath (c : Call) : List Observation :=
  [event c.base 38 (some (c.frame+16,8)),
   event c.base 39,
   event c.base 40 (some (c.frame+24,8)),
   event c.base 41,
   event c.base 42 (some (c.frame+80,8)),
   event c.base 43 (some (c.frame+88,8)),
   event c.base 44 (some (c.frame+112,8)),
   event c.base 45,
   event c.base 46 (some (c.frame+72,8)),
   event c.base 47 (some (c.frame+96,8)),
   event c.base 48 (some (c.frame+104,8)),
   event c.base 49,
   event c.base 50]
def submitPath (c : Call) : List Observation :=
  [event c.base 51 (some (c.frame+48,8)),
   event c.base 52 (some (c.frame+72,8)),
   event c.base 53,
   event c.base 54 (some (c.frame+80,8)),
   event c.base 55 (some (c.frame+24,8)),
   event c.base 56 (some (c.request+24,8)),
   event c.base 57 (some (c.frame+88,8)),
   event c.base 58 (some (c.frame+56,8)),
   event c.base 59 (some (c.frame+96,8)),
   event c.base 60 (some (c.frame+64,8)),
   event c.base 61 (some (c.frame+104,8)),
   event c.base 62 (some (c.frame+16,8)),
   event c.base 63,
   event c.base 64,
   event c.base 65]
def inspectOpenPath (c : Call) : List Observation :=
  [event c.base 66 (some (c.frame+112,8)),
   event c.base 67]
def requestPath (c : Call) : List Observation :=
  [event c.base 68,
   event c.base 69 (some (c.frame+72,8)),
   event c.base 70,
   event c.base 71 (some (c.frame+80,8)),
   event c.base 72 (some (c.frame+32,8)),
   event c.base 73,
   event c.base 74]
def checkRoomPath (c : Call) : List Observation :=
  [event c.base 75]
def reportPath (c : Call) : List Observation :=
  [event c.base 76 (some (c.frame+32,8)),
   event c.base 77 (some (c.actions+8,8)),
   event c.base 78 (some (c.actions+16,8)),
   event c.base 79,
   event c.base 80,
   event c.base 81,
   event c.base 82 (some (c.frame+24,8)),
   event c.base 83 (some (c.request+24,8)),
   event c.base 84 (some (ShellEvent.dest c.actions (action c.q)+16,8)),
   event c.base 85 (some (c.frame+40,8)),
   event c.base 86 (some (ShellEvent.dest c.actions (action c.q)+24,8))]
def finishPath (c : Call) : List Observation :=
  [event c.base 87,
   event c.base 88 (some (c.frame+8,8)),
   event c.base 89,
   event c.base 90]

inductive Block where
  | code (path : List Observation)
  | lookup | allocate | copy | attempt | notify

def Piece (c : Call) (p : Mapping) (u v : Machine) : Block → Prop
  | .code path => Segment c.base c.caller u path v
  | .lookup => Peer.RISCV64.Entry c.lookup p u ∧
      c.lookup.initialWord p u = c.q.handle ∧
      (∀ j, j < c.q.peers.count → loadWord p u (c.state+word (c.q.peers.start+j*184)) =
        c.q.headers (c.q.peers.start+j*184)) ∧ Peer.RISCV64.Run c.lookup p u v
  | .allocate => HeapAlloc.RISCV64.Boundary c.allocate p u ∧ HeapAlloc.RISCV64.Run c.allocate u v
  | .copy => CopyEntry c p u ∧ (Copy.RISCV64.readCopyJob p u c.jobPtr).toJob = copyJob c.q ∧
      Copy.RISCV64.Serial c.copy c.jobPtr c.src c.dst (c.base+204) p u v
  | .attempt => StreamOpen.RISCV64.Boundary c.attempt p u ∧ StreamOpen.RISCV64.Run c.attempt p u v
  | .notify => NotifyEntry c p u ∧ ActionReserve.RISCV64.Run u v c.notify c.actions (c.frame+72)
      (c.base+300) (action c.q)

def Chain (c : Call) (p : Mapping) (u v : Machine) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece c p u w k ∧ Chain c p w v ks

def failureRoute (c : Call) : List Block :=
  [.code (requestPath c),.notify,.code (checkRoomPath c)] ++
  (if ShellEvent.Fits (action c.q) then [.code (reportPath c)] else []) ++ [.code (finishPath c)]

def streamRoute (c : Call) : List Block :=
  [.code (prepareCopyPath c),.copy,.code (submitPath c),.attempt,.code (inspectOpenPath c)] ++
  (if opened c.q = 0 then failureRoute c else [.code (finishPath c)])

def heapRoute (c : Call) : List Block :=
  [.code (preparePath c),.allocate,.code (reservePath c)] ++
  (if allocation c.q = 0 then failureRoute c else streamRoute c)

def route (c : Call) : List Block :=
  [.code (savePath c),.lookup,.code (checkPath c)] ++
  (if peer c.q = 0 then failureRoute c else
    .code (inspectPath c) :: (if phase c.q ≠ 6 then failureRoute c else heapRoute c))

def Run (c : Call) (p : Mapping) (s t : Machine) := Chain c p s t (route c)

end Libp2p.OnOpenStream.RISCV64
