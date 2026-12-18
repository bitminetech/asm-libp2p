import Models.QOpenedARM64Segments

namespace Libp2p.QOpened.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def invoke (s : State) (back first key third : Word) (m : Memory) : State :=
  let t := ({s with mem := m, sp := frame s} : State)
  let t := (t.writeReg64 .x29 (frame s)).writeReg64 .lr back
  ((t.writeReg64 .x0 first).writeReg64 .x1 key).writeReg64 .x2 third

local instance : Stream.ARM64.Placement := streamPlacement

def lookupMem (s : State) (q : Request) := Memory.write64 (saved s q) (frame s+56) q.tag

def looked (b : Word) (s : State) (q : Request) :=
  Stream.ARM64.finalMemory (invoke s (b+64) (ptr s) (frame s+56) (frame s+48) (lookupMem s q)) q.streams

def cancelMem (s : State) (m : Memory) := Memory.write64 m (frame s+64) 4

def abortStream (b : Word) (s : State) (m : Memory) (t : StreamAbort.Request) :=
  StreamAbort.ARM64.result (b-44048) (invoke s (b+172) (ptr s) (frame s+48) (out s) (cancelMem s m)) t

def resolved (b : Word) (s : State) (q : Request) :=
  QConnOf.ARM64.referenceMemory (invoke s (b+188) (ptr s) (arg s+24) (frame s+72) (saved s q)) q.lookup

def createMem (s : State) (m : Memory) (w : Word) :=
  Memory.write64 (Memory.write64 m (frame s+80) w) (frame s+88) 0

def createStream (b : Word) (s : State) (m : Memory) (t : StreamNew.Request) :=
  StreamNew.ARM64.result (invoke s (b+252) (ptr s) (frame s+72) (frame s+48) (createMem s m t.wire)) t

def resetStream (b : Word) (s : State) (q : Request) (m : Memory) (t : QReset.Input) :=
  QReset.ARM64.finalMemory (invoke s (b+292) (ptr s+word q.events) (frame s+40) (0) (m)) t

def bindStream (b : Word) (s : State) (m : Memory) (t : QStreamBind.Binding) :=
  QStreamBind.ARM64.referenceMemory (invoke s (b+308) (ptr s) (frame s+40) (0) (m)) t

def initial (b : Word) (s : State) (q : Request) := if q.tag = 0 then resolved b s q else looked b s q

def pending (b : Word) (s : State) (q : Request) :=
  if decision q = .create then createStream b s (initial b s q) q.create else initial b s q

def result (b : Word) (s : State) (q : Request) :=
  reference (createStream b s) (bindStream b s) (abortStream b s) (resetStream b s q) q (initial b s q)

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : arg t = p
  input : ptr t = src
  fp : t.readReg64 .x29 = frame s
  mem : t.mem = m

def lookupArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-78000) (b+64) (ptr s) (frame s+56) (lookupMem s q) ∧
    out u = (frame s+48)

def cancelArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-44048) (b+172) (ptr s) (frame s+48) (cancelMem s (looked b s q)) ∧
    out u = (out s)

def resolveArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-1856) (b+188) (ptr s) (arg s+24) (saved s q) ∧
    out u = (frame s+72)

def createArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-47008) (b+252) (ptr s) (frame s+72) (createMem s (resolved b s q) q.wire) ∧
    out u = (frame s+48)

def rejectArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-2176) (b+292) (ptr s+word q.events) (frame s+40) (pending b s q)

def bindArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-1568) (b+308) (ptr s) (frame s+40) (pending b s q)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 78144 ≤ b.toNat ∧ b.toNat + 320 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) (out s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 1408 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 128 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 80, s.readReg64 .lr ≠ b+word (4 * i.val)
  inputSpan : (arg s).toNat + 40 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 320 a ∧ ¬Contains (arg s) 40 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  privateStack : ∀ a, nested s a →
    ¬scratch s a ∧ ¬Contains (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 40 → s.mem.canRead (arg s+word i) 8 = true
  actionSpan : (out s).toNat + q.capacity ≤ 2^64
  actionAlign : (out s).toNat % 8 = 0
  actionSeparate : ∀ x, Contains (out s) q.capacity x →
    ¬scratch s x ∧ ¬Contains (ptr s) q.extent x ∧ ¬nested s x
  actionAccess : ∀ i, i+8 ≤ q.capacity → s.mem.canRead (out s+word i) 8 = true ∧
    s.mem.canWrite (out s+word i) 8 = true
  lookupSpace : q.tag ≠ 0 → ∀ u, lookupArgs b s u q →
    ∀ x, MplexHeader.Span (Stream.ARM64.frame u) 48 x → nested s x
  lookupEntry : q.tag ≠ 0 → ∀ u, lookupArgs b s u q → Stream.ARM64.Entry (b-78000) u q.extent q.streams
  cancelSpace : decision q = .abort → ∀ u, cancelArgs b s u q →
    ∀ x, StreamAbort.ARM64.owned u q.abort x → edits s q x
  cancelEntry : decision q = .abort → ∀ u, cancelArgs b s u q → StreamAbort.ARM64.CallBoundary (b-44048) u q.abort
  resolveSpace : q.tag = 0 → ∀ u, resolveArgs b s u q →
    ∀ x, QConnOf.ARM64.WriteAllowed u q.lookup x → Contains (frame s+72) 8 x
  resolveEntry : q.tag = 0 → ∀ u, resolveArgs b s u q → QConnOf.ARM64.Entry (b-1856) u q.lookup
  createSpace : decision q = .create → ∀ u, createArgs b s u q →
    ∀ x, StreamNew.ARM64.owned u q.create x → edits s q x ∨ Contains (frame s+48) 8 x
  createEntry : decision q = .create → ∀ u, createArgs b s u q → StreamNew.ARM64.CallBoundary (b-47008) u q.create
  rejectSpace : rejects q → ∀ u, rejectArgs b s u q →
    ∀ x, (fun x => MplexHeader.Span (QReset.ARM64.frame u) 64 x ∨ QReset.ARM64.QueueWrites u (reset q) x) x → edits s q x
  rejectEntry : rejects q → ∀ u, rejectArgs b s u q → QReset.ARM64.Entry (b-2176) u (reset q)
  bindSpace : binds q → ∀ u, bindArgs b s u q →
    ∀ x, QStreamBind.ARM64.WriteAllowed u q.binding x → edits s q x
  bindEntry : binds q → ∀ u, bindArgs b s u q → QStreamBind.ARM64.Entry (b-1568) u q.binding

inductive Block where
  | code (path : List (Fin 80))
  | lookup | cancel | resolve | create | reject | bind

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .lookup => lookupArgs b s u q ∧ Stream.ARM64.Entry (b-78000) u q.extent q.streams ∧
      Stream.ARM64.Run (b-78000) u q.streams v
  | .cancel => cancelArgs b s u q ∧ StreamAbort.ARM64.CallBoundary (b-44048) u q.abort ∧
      StreamAbort.ARM64.Run (b-44048) u v q.abort
  | .resolve => resolveArgs b s u q ∧ QConnOf.ARM64.Entry (b-1856) u q.lookup ∧
      QConnOf.ARM64.Run (b-1856) u q.lookup v
  | .create => createArgs b s u q ∧ StreamNew.ARM64.CallBoundary (b-47008) u q.create ∧
      StreamNew.ARM64.Run (b-47008) u v q.create
  | .reject => rejectArgs b s u q ∧ QReset.ARM64.Entry (b-2176) u (reset q) ∧
      QReset.ARM64.Run (b-2176) u (reset q) v
  | .bind => bindArgs b s u q ∧ QStreamBind.ARM64.Entry (b-1568) u q.binding ∧
      QStreamBind.ARM64.Run (b-1568) u q.binding v

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks


def finishRoute : List Block := [.code finishPath]

def bindRoute : List Block := [.code bindPath,.bind,.code finishPath]

def rejectRoute : List Block := [.code rejectPath,.reject,.code rejectedPath,.code finishPath]

def unwantedRoute (q : Request) : List Block :=
  .code unwantedPath :: (if q.wire = 0 then finishRoute else rejectRoute)

def kindRoute (q : Request) : List Block :=
  .code kindPath :: (if q.wire = 0 then [.code cancelPath,.cancel,.code cancelledPath,.code finishPath] else bindRoute)

def matchRoute (q : Request) : List Block :=
  .code matchConnPath :: (if q.transport ≠ q.connection then unwantedRoute q else kindRoute q)

def transportRoute (q : Request) : List Block :=
  .code transportPath :: (if q.flags &&& 1024 = 0 then unwantedRoute q else matchRoute q)

def waitingRoute (q : Request) : List Block :=
  .code waitingPath :: (if q.existing ≠ 0 then unwantedRoute q else transportRoute q)

def localRoute (q : Request) : List Block :=
  .code findPath :: .lookup :: .code checkPath ::
    (if localSlot q = 0 then unwantedRoute q else waitingRoute q)

def createRoute (q : Request) : List Block :=
  .code createPath :: .create :: .code madePath ::
    (if allocated q = 0 then unwantedRoute q else .code acceptPath :: bindRoute)

def wireRoute (q : Request) : List Block :=
  .code wirePath :: (if q.wire = 0 then finishRoute else createRoute q)

def inspectRoute (q : Request) : List Block :=
  .code inspectPath :: (if phase q ≠ 6 then unwantedRoute q else wireRoute q)

def inboundRoute (q : Request) : List Block :=
  .code resolvePath :: .resolve :: .code foundPath ::
    (if inbound q = 0 then unwantedRoute q else inspectRoute q)

def route (q : Request) : List Block :=
  .code savePath :: (if q.tag = 0 then inboundRoute q else localRoute q)

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

end Libp2p.QOpened.ARM64
