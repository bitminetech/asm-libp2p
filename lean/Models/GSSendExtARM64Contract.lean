import Models.GSRpcARM64Contract
import Models.GSPushARM64Contract
import Models.GSSendExtARM64
import Models.HeapFreeARM64Path
import Requirements.GSSendExt
import Models.GSAllocARM64Contract
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.GSSendExt.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 32
def localBytes (s : State) := Contains (frame s) 32
def stateBytes (s : State) (q : Request) := Contains (ptr s) q.heap.extent
def requestBytes (s : State) := Contains (arg s) 48
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a ∨ requestBytes s a

def spills (s : State) :=
  let m := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
  (m.write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)

def nested (s : State) := {s with sp := frame s}

def reserve (b : Word) (s : State) (q : Request) (m : Memory) :=
  let f := frame s - 32
  let h := (m.write64 f (frame s)).write64 (f+8) (b+44)
  let m' := (h.write64 (f+16) (ptr s)).write64 (f+24) (arg s)
  GSRpc.reference Memory.write64 Memory.write8 id (ptr s) (arg s) (rpc q) m'

def publish (b : Word) (s : State) (q : Request) (m : Memory) :=
  let f := frame s - 32
  let h := (m.write64 f (frame s)).write64 (f+8) (b+108)
  GSPush.reference Memory.write64 id (ptr s) (arg s) q.push h

def saved (s : State) := prepare Memory.write64 (arg s) (spills s)
def submitted (_b : Word) (s : State) := saved s

def allocated (b : Word) (s : State) (q : Request) := reserve b s q (saved s)
def filled (b : Word) (s : State) (q : Request) :=
  fill Memory.write64 Memory.write8 (ptr s) (arg s) q (allocated b s q)
def offered (b : Word) (s : State) (q : Request) :=
  filled b s q
def result (b : Word) (s : State) (q : Request) :=
  reference Memory.write64 Memory.write8 (reserve b s q) (publish b s q) (ptr s) (arg s) q (spills s)

def innerBytes (s : State) := Contains (frame s-32) 32
def footprint (s : State) (q : Request) (a : Word) := owned s q a ∨ innerBytes s a
structure ReserveLayout (b : Word) (s : State) (q : Request) : Prop where
  code : GSRpc.ARM64.HasImage (b+7600) s.mem
  callee : GSAlloc.ARM64.HasImage ((b+7600)-1744) s.mem
  codeExtent : (b+7600).toNat + 208 ≤ 2^64
  codeStart : 1744 ≤ (b+7600).toNat
  request : ∀ i, i % 8 = 0 → i+8 ≤ 40 → s.mem.canRead (arg s+word i) 8 = true ∧
    s.mem.canWrite (arg s+word i) 8 = true
  headerWrite : GSRpc.chunk (rpc q) ≠ 0 → ∀ i < (GSRpc.header (rpc q)).length, s.mem.canWrite (GSRpc.start (ptr s) (rpc q)+word i) 1 = true
  rights : ∀ i, GSAlloc.Slot (rpc q).heap i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  requestSpan : (arg s).toNat + 40 ≤ 2^64
  requestAlignment : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + (rpc q).heap.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : (frame s).toNat % 16 = 0
  stackExtent : 32 ≤ (frame s).toNat
  stack : ∀ i, i + 8 ≤ 32 → s.mem.canRead (GSRpc.ARM64.frame (nested s)+word i) 8 = true ∧
    s.mem.canWrite (GSRpc.ARM64.frame (nested s)+word i) 8 = true
  disjoint : ∀ a, GSRpc.ARM64.stateBytes (nested s) (rpc q) a → ¬GSRpc.ARM64.localBytes (nested s) a
  unaliased : ∀ a, GSRpc.ARM64.localBytes (nested s) a ∨ GSRpc.ARM64.stateBytes (nested s) (rpc q) a → ¬GSRpc.ARM64.requestBytes (nested s) a
  separate : ∀ a, GSRpc.ARM64.owned (nested s) (rpc q) a → ¬Contains (b+7600) 208 a ∧ ¬Contains ((b+7600)-1744) 268 a ∧
    ¬Contains (b+44) 4 a
  returnOutside : ∀ i : Fin 52, (b+44) ≠ (b+7600) + word (4 * i.val)
  returnExecutable : s.mem.canExec (b+44) 4 = true
  returnAlignment : (b+44).toNat % 4 = 0

structure PublishLayout (b : Word) (s : State) (q : Request) : Prop where
  code : GSPush.ARM64.HasImage (b-44320) s.mem
  callee : HeapFree.ARM64.HasImage ((b-44320)-51552) s.mem
  codeExtent : (b-44320).toNat + 172 ≤ 2^64
  codeStart : 51552 ≤ (b-44320).toNat
  request : s.mem.canRead (arg s) 8 = true
  peerRead : s.mem.canRead (arg s+8) 8 = true
  peerWrite : s.mem.canWrite (arg s+8) 8 = true
  rights : ∀ i, HeapFree.Slot q.push.heap i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  requestSpan : (arg s).toNat + 16 ≤ 2^64
  requestAlignment : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.push.heap.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : (frame s).toNat % 16 = 0
  stackExtent : 32 ≤ (frame s).toNat
  stack : ∀ i, i + 8 ≤ 32 → s.mem.canRead (GSPush.ARM64.frame (nested s)+word i) 8 = true ∧
    s.mem.canWrite (GSPush.ARM64.frame (nested s)+word i) 8 = true
  disjoint : ∀ a, GSPush.ARM64.stateBytes (nested s) q.push a → ¬GSPush.ARM64.localBytes (nested s) a
  unaliased : ∀ a, GSPush.ARM64.localBytes (nested s) a ∨ GSPush.ARM64.stateBytes (nested s) q.push a → ¬Contains (arg s+8) 8 a
  separate : ∀ a, GSPush.ARM64.owned (nested s) q.push a → ¬Contains (b-44320) 172 a ∧ ¬Contains ((b-44320)-51552) 228 a ∧
    ¬Contains (arg s) 8 a ∧ ¬Contains (b+108) 4 a
  returnOutside : ∀ i : Fin 43, (b+108) ≠ (b-44320) + word (4 * i.val)
  returnExecutable : s.mem.canExec (b+108) 4 = true
  returnAlignment : (b+108).toNat % 4 = 0

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 120 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  request : ∀ i, i % 8 = 0 → i+8 ≤ 48 → s.mem.canRead (arg s+word i) 8 = true ∧
    s.mem.canWrite (arg s+word i) 8 = true
  rights : ∀ i, GSAlloc.Slot q.heap i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  requestSpan : (arg s).toNat + 48 ≤ 2^64
  requestAlignment : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  stack : ∀ i, i + 8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  unaliased : ∀ a, localBytes s a ∨ stateBytes s q a → ¬requestBytes s a
  returnOutside : ∀ i : Fin 30, s.readReg64 .lr ≠ base + word (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0


  reserveLayout : ReserveLayout base s q
  publishLayout : PublishLayout base s q
  metadata : q.enabled ≠ 0 → place q ≠ 0 →
    Metadata (Memory.read64 (offered base s q)) (ptr s) q.push
  inner : ∀ x, innerBytes s x → ¬localBytes s x ∧ ¬stateBytes s q x ∧ ¬requestBytes s x

  payloadWrite : place q ≠ 0 → ∀ i < 4, s.mem.canWrite (GSSendExt.address (ptr s) q+word i) 1 = true
  separate : ∀ a, footprint s q a → ¬Contains base 120 a ∧ ¬Contains (base+7600) 208 a ∧
    ¬Contains (base+7600-1744) 268 a ∧ ¬Contains (base-44320) 172 a ∧
    ¬Contains (base-44320-51552) 228 a ∧ ¬Contains (s.readReg64 .lr) 4 a

def accesses (s : State) (i : Instr) : List Access :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    [.write a 8, .write (a+8) 8]
  | _ => PeerRelease.ARM64.accesses s i

def grant (s : State) (i : Instr) : Prop :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    s.spAligned = true ∧ s.mem.canWrite a 8 = true ∧ s.mem.canWrite (a+8) 8 = true
  | .ldp .W64 false _ _ _ => s.spAligned = true ∧ PeerRelease.ARM64.permitted s i
  | _ => PeerRelease.ARM64.permitted s i

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 30)
      (pc : s.pc = b + BitVec.ofNat 64 (4 * i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def Preserved (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)


def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a, ¬footprint s q a → t.mem.cells a = s.mem.cells a)

def initial (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[.write (frame s+24) 8]),
   (b+16,[.read ((ptr s)+1216) 8]),
   (b+20,[])]

def reservePhase (b : Word) (s : State) : List Observation :=
  [(b+24,[]),
   (b+28,[.write ((arg s)+16) 8]),
   (b+32,[]),
   (b+36,[.write ((arg s)+24) 8]),
   (b+40,[])]

def checkPhase (b : Word) (s : State) : List Observation :=
  [(b+44,[.read (frame s+24) 8]),
   (b+48,[.read ((arg s)+8) 8]),
   (b+52,[])]

def fillPhase (b : Word) (s : State) (a : Word) : List Observation :=
  [(b+56,[.read (frame s+16) 8]),
   (b+60,[]),
   (b+64,[]),
   (b+68,[.write (a+0) 1]),
   (b+72,[]),
   (b+76,[.write (a+1) 1]),
   (b+80,[]),
   (b+84,[.write (a+2) 1]),
   (b+88,[]),
   (b+92,[.write (a+3) 1]),
   (b+96,[.read ((arg s)+40) 8]),
   (b+100,[.write ((arg s)+8) 8]),
   (b+104,[])]

def exitPhase (b : Word) (s : State) : List Observation :=
  [(b+108,[]),
   (b+112,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+116,[])]


end Libp2p.GSSendExt.ARM64
