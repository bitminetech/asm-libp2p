import Requirements.AppStreamRISCV64Equal
import Requirements.StreamAbortRISCV64Equal
import Requirements.StreamQueueRISCV64Equal
import Models.OnStreamWriteRISCV64
import Requirements.OnStreamWrite
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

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
def Call.frame (c : Call) := c.stack-80
def Call.localMem (c : Call) : Region := ⟨c.frame,80⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.row.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,32+c.q.queue.count⟩
def Call.actionMem (c : Call) : Region := ⟨c.actions,c.q.abort.failure.extent⟩
def Call.lookup (c : Call) : AppStream.RISCV64.Call :=
  ⟨c.base-64,c.state,c.request+16,c.frame+56,c.frame,c.base+32,c.q.row.extent,c.q.row.streams⟩
def Call.enqueue (c : Call) : StreamQueue.RISCV64.Call :=
  ⟨c.base+50592,c.state,c.frame+40,c.request+32,c.frame,c.base+112,c.q.queue⟩
def Call.abort (c : Call) : StreamAbort.RISCV64.Call :=
  ⟨c.base-1808,c.state,c.frame+56,c.actions,c.frame,c.base+140,c.q.abort⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.writable (c : Call) (a : Address) :=
  a = c.frame ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨ a = c.frame+40 ∨ a = c.frame+48 ∨ a = c.frame+64 ∨ a = c.frame+72
def Call.edits (c : Call) (a : Address) :=
  c.lookup.wholeFrame.Contains a ∨ c.stateMem.Contains a ∨ c.actionMem.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 40 ≤ i ∧ i < 80 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.work (c : Call) (x : Address) := c.localMem.Contains x ∨ c.lookup.wholeFrame.Contains x
def Call.field (c : Call) (a : Address) :=
  a = c.request+16 ∨
  a = c.request+24 ∨
  a = c.state+word (selected c.q)+24 ∨
  a = c.state+word (selected c.q)+104 ∨
  a = c.state+720
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (a = c.frame ∨ a = c.frame+16 ∨ a = c.frame+24 ∨ a = c.frame+32 ∨
    a = c.frame+56 ∨ c.field a)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v

def spills (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (storeWord p (storeWord p s c.frame c.caller)
    (c.frame+16) c.state) (c.frame+24) c.request) (c.frame+32) c.actions
def marked (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+64) c.q.row.handle
def queued (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p s (c.frame+40) 0) (c.frame+48) (count c.q)
def enqueue (c : Call) (p : Mapping) (s : Machine) :=
  StreamQueue.RISCV64.result c.enqueue p (queued c p s)
def abort (c : Call) (p : Mapping) (s : Machine) :=
  StreamAbort.RISCV64.result c.abort p (storeWord p s (c.frame+72) 4)
def beforeAbort (c : Call) (p : Mapping) (s : Machine) :=
  if limit c.q < total c.q then marked c p s else enqueue c p (marked c p s)
def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (enqueue c p) (abort c p) c.q (if route c.q = .ignore then s else marked c p s)
def CheckMem (c : Call) (p : Mapping) (s t : Machine) :=
  MplexHeader.RISCV64.Outside p (spills c p s) t [c.lookup.wholeFrame,c.lookup.out] ∧
  loadWord p t (c.frame+56) = word (selected c.q)
def Args (c : Call) (t : Machine) (pc lr x y : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some c.state ∧ t.regs.get? .x11 = some x ∧ t.regs.get? .x12 = some y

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
  space : 144 ≤ c.stack.toNat
  heapValid : c.stateMem.Valid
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
  fieldApart : ∀ a, c.field a → ∀ i < 8, ∀ b, c.work b →
    p.physical (address a i) ≠ p.physical b
  actionValid : c.actionMem.Valid
  actionAligned : c.actions.toNat % 8 = 0
  separate : ∀ a, c.actionMem.Contains a → ¬c.stateMem.Contains a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  lookupEven : (c.base-64).toNat % 2 = 0
  queueEven : (c.base+50592).toNat % 2 = 0
  abortEven : (c.base-1808).toNat % 2 = 0
  inputs : Inputs (loadWord p s) c.state c.request c.q
  stateWords : ∀ i, i+8 ≤ c.q.row.extent → loadWord p s (c.state+word i) = c.q.row.read i
  lookupEntry : ∀ t : Machine, Stable p s t →
    Args c t (c.base-64) (c.base+32) (c.request+16) (c.frame+56) →
    t.mem = (spills c p s).mem → AppStream.RISCV64.Entry c.lookup p t
  queueEntry : Active c.q → Fits c.q → ∀ z t : Machine, CheckMem c p s z → Stable p s t →
    Args c t (c.base+50592) (c.base+112) (c.frame+40) (c.request+32) →
    t.mem = (queued c p (marked c p z)).mem → StreamQueue.RISCV64.Boundary c.enqueue p t
  queueWrites : Active c.q → Fits c.q → ∀ a, c.enqueue.owned a → c.rest a
  abortEntry : Reject c.q → ∀ z t : Machine, CheckMem c p s z → Stable p s t →
    Args c t (c.base-1808) (c.base+140) (c.frame+56) c.actions →
    t.mem = (storeWord p (beforeAbort c p z) (c.frame+72) 4).mem →
    StreamAbort.RISCV64.Boundary c.abort p t
  abortWrites : Reject c.q → ∀ a, c.abort.owned a → c.rest a

def event (base : Address) (i : Fin 39) (data : Option (Address × Nat) := none) : Observation :=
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
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.frame+32,8)),
   event c.base 5,
   event c.base 6,
   event c.base 7]

def missing (c : Call) : List Observation :=
  [event c.base 8 (some (c.frame+56,8)),
   event c.base 9]

def closed (c : Call) : List Observation :=
  [event c.base 8 (some (c.frame+56,8)),
   event c.base 9,
   event c.base 10 (some (c.frame+16,8)),
   event c.base 11 (some (c.frame+24,8)),
   event c.base 12,
   event c.base 13 (some (c.state+word (selected c.q)+24,8)),
   event c.base 14,
   event c.base 15]

def active (c : Call) : List Observation :=
  [event c.base 8 (some (c.frame+56,8)),
   event c.base 9,
   event c.base 10 (some (c.frame+16,8)),
   event c.base 11 (some (c.frame+24,8)),
   event c.base 12,
   event c.base 13 (some (c.state+word (selected c.q)+24,8)),
   event c.base 14,
   event c.base 15,
   event c.base 16 (some (c.request+16,8)),
   event c.base 17 (some (c.frame+64,8)),
   event c.base 18 (some (c.request+24,8)),
   event c.base 19 (some (c.state+word (selected c.q)+104,8)),
   event c.base 20,
   event c.base 21 (some (c.state+720,8)),
   event c.base 22]

def queuePath (c : Call) : List Observation :=
  [event c.base 23 (some (c.frame+40,8)),
   event c.base 24 (some (c.frame+48,8)),
   event c.base 25,
   event c.base 26,
   event c.base 27]

def abortPath (c : Call) : List Observation :=
  [event c.base 29,
   event c.base 30 (some (c.frame+72,8)),
   event c.base 31 (some (c.frame+16,8)),
   event c.base 32,
   event c.base 33 (some (c.frame+32,8)),
   event c.base 34]

def epilogue (c : Call) : List Observation :=
  [event c.base 35,
   event c.base 36 (some (c.frame,8)),
   event c.base 37,
   event c.base 38]

def selectPath (c : Call) :=
  if selected c.q = 0 then missing c else if inactive c.q ≠ 0 then closed c else active c

def SegmentAt (c : Call) := Segment c.base c.caller

open scoped Classical in
def QueueRun (c : Call) (p : Mapping) (s t : Machine) :=
  if Active c.q ∧ Fits c.q then ∃ x y, SegmentAt c s (queuePath c) x ∧
    StreamQueue.RISCV64.Boundary c.enqueue p x ∧ StreamQueue.RISCV64.Run c.enqueue x y ∧ SegmentAt c y [event c.base 28] t
  else s = t

open scoped Classical in
def AbortRun (c : Call) (p : Mapping) (s t : Machine) :=
  if Reject c.q then ∃ x, SegmentAt c s (abortPath c) x ∧
    StreamAbort.RISCV64.Boundary c.abort p x ∧ StreamAbort.RISCV64.Run c.abort p x t
  else s = t

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ x y z v w, SegmentAt c s (initial c) x ∧
    AppStream.RISCV64.Entry c.lookup p x ∧ AppStream.RISCV64.Run c.lookup p x y ∧
    SegmentAt c y (selectPath c) z ∧ QueueRun c p z v ∧ AbortRun c p v w ∧ SegmentAt c w (epilogue c) t

end Libp2p.OnStreamWrite.RISCV64
