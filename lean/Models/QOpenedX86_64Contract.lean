import Models.QOpenedX86_64Segments

namespace Libp2p.QOpened.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def invoke (s : Cpu) (back first key third : Word) (m : Mem) : Cpu :=
  {s with regs := {s.regs with rsp := link s, rdi := first, rsi := key, rdx := third}, mem := write m (link s) back}

local instance : Stream.X86_64.Placement := streamPlacement
local instance : QReset.X86_64.Placement := qResetPlacement

def lookupMem (s : Cpu) (q : Request) := write (saved s q) (frame s+72) q.tag

def looked (b : Word) (s : Cpu) (q : Request) :=
  Stream.X86_64.returnMemory (b-81584) (invoke s (b+73) (ptr s) (frame s+72) (frame s+64) (lookupMem s q)) q.streams

def cancelMem (s : Cpu) (m : Mem) := write m (frame s+80) 4

def abortStream (b : Word) (s : Cpu) (m : Mem) (t : StreamAbort.Request) :=
  StreamAbort.X86_64.result (b-46640) (invoke s (b+222) (ptr s) (frame s+64) (out s) (cancelMem s m)) t

def resolved (b : Word) (s : Cpu) (q : Request) :=
  QConnOf.X86_64.referenceMemory (invoke s (b+241) (ptr s) (arg s+24) (frame s+88) (saved s q)) q.lookup

def createMem (s : Cpu) (m : Mem) (w : Word) :=
  write (write m (frame s+96) w) (frame s+104) 0

def createStream (b : Word) (s : Cpu) (m : Mem) (t : StreamNew.Request) :=
  StreamNew.X86_64.result (b-49520) (invoke s (b+314) (ptr s) (frame s+88) (frame s+64) (createMem s m t.wire)) t

def resetStream (b : Word) (s : Cpu) (q : Request) (m : Mem) (t : QReset.Input) :=
  QReset.X86_64.finalMemory (b-1984) (invoke s (b+361) (ptr s+word q.events) (frame s+56) (0) (m)) t

def bindStream (b : Word) (s : Cpu) (m : Mem) (t : QStreamBind.Binding) :=
  QStreamBind.X86_64.referenceMemory (invoke s (b+378) (ptr s) (frame s+56) (0) (m)) t

def initial (b : Word) (s : Cpu) (q : Request) := if q.tag = 0 then resolved b s q else looked b s q

def pending (b : Word) (s : Cpu) (q : Request) :=
  if decision q = .create then createStream b s (initial b s q) q.create else initial b s q

def result (b : Word) (s : Cpu) (q : Request) :=
  reference (createStream b s) (bindStream b s) (abortStream b s) (resetStream b s q) q (initial b s q)

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : arg t = p
  input : ptr t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

def lookupArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-81584) (b+73) (ptr s) (frame s+72) (write (lookupMem s q) (link s) (b+73)) ∧
    out u = (frame s+64)

def cancelArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-46640) (b+222) (ptr s) (frame s+64) (write (cancelMem s (looked b s q)) (link s) (b+222)) ∧
    out u = (out s)

def resolveArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-1696) (b+241) (ptr s) (arg s+24) (write (saved s q) (link s) (b+241)) ∧
    out u = (frame s+88)

def createArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-49520) (b+314) (ptr s) (frame s+88) (write (createMem s (resolved b s q) q.wire) (link s) (b+314)) ∧
    out u = (frame s+64)

def rejectArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-1984) (b+361) (ptr s+word q.events) (frame s+56) (write (pending b s q) (link s) (b+361))

def bindArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-1456) (b+378) (ptr s) (frame s+56) (write (pending b s q) (link s) (b+378))

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 81712 ≤ b.toNat ∧ b.toNat + 400 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 1440 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) (out s) q
  cLookup : canonical (b-81584) = true
  cCancel : canonical (b-46640) = true
  cResolve : canonical (b-1696) = true
  cCreate : canonical (b-49520) = true
  cReject : canonical (b-1984) = true
  cBind : canonical (b-1456) = true
  branches : ∀ off ∈ offsets, canonical (b+word off) = true
  stack : ∀ i, i+8 ≤ 152 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  inputSpan : (arg s).toNat + 40 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 40 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  privateStack : ∀ a, nested s a →
    ¬scratch s a ∧ ¬Region (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 40 → r.read (arg s+word i) 8
  actionSpan : (out s).toNat + q.capacity ≤ 2^64
  actionAlign : (out s).toNat % 8 = 0
  actionSeparate : ∀ x, Region (out s) q.capacity x →
    ¬scratch s x ∧ ¬Region (ptr s) q.extent x ∧ ¬nested s x
  actionAccess : ∀ i, i+8 ≤ q.capacity → r.read (out s+word i) 8 ∧ r.write (out s+word i) 8
  lookupSpace : q.tag ≠ 0 → ∀ u, lookupArgs b s u q →
    ∀ x, MplexHeader.Span (Stream.X86_64.privateStack u) 64 x → nested s x
  lookupEntry : q.tag ≠ 0 → ∀ u, lookupArgs b s u q → Stream.X86_64.Entry (b-81584) u q.extent q.streams
  cancelSpace : decision q = .abort → ∀ u, cancelArgs b s u q →
    ∀ x, StreamAbort.X86_64.owned u q.abort x → edits s q x
  cancelEntry : decision q = .abort → ∀ u, cancelArgs b s u q → StreamAbort.X86_64.Boundary r (b-46640) u q.abort
  resolveSpace : q.tag = 0 → ∀ u, resolveArgs b s u q →
    ∀ x, QConnOf.X86_64.WriteAllowed u q.lookup x → Region (frame s+88) 8 x
  resolveEntry : q.tag = 0 → ∀ u, resolveArgs b s u q → QConnOf.X86_64.Entry (b-1696) u q.lookup
  createSpace : decision q = .create → ∀ u, createArgs b s u q →
    ∀ x, StreamNew.X86_64.owned u q.create x → edits s q x ∨ Region (frame s+64) 8 x
  createEntry : decision q = .create → ∀ u, createArgs b s u q → StreamNew.X86_64.Boundary r (b-49520) u q.create
  rejectSpace : rejects q → ∀ u, rejectArgs b s u q →
    ∀ x, (fun x => MplexHeader.Span (QReset.X86_64.stack u) 88 x ∨ QReset.X86_64.QueueWrites u (reset q) x) x → edits s q x ∨ Region (link s) 8 x
  rejectEntry : rejects q → ∀ u, rejectArgs b s u q → QReset.X86_64.Entry (b-1984) u (reset q)
  bindSpace : binds q → ∀ u, bindArgs b s u q →
    ∀ x, QStreamBind.X86_64.WriteAllowed u q.binding x → edits s q x
  bindEntry : binds q → ∀ u, bindArgs b s u q → QStreamBind.X86_64.Entry (b-1456) u q.binding

inductive Block where
  | code (path : List (Fin 88))
  | lookup | cancel | resolve | create | reject | bind

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .lookup => lookupArgs b s u q ∧ Stream.X86_64.Entry (b-81584) u q.extent q.streams ∧
      Stream.X86_64.Run (b-81584) u q.streams v
  | .cancel => cancelArgs b s u q ∧ StreamAbort.X86_64.Boundary r (b-46640) u q.abort ∧
      StreamAbort.X86_64.Run r (b-46640) u v q.abort
  | .resolve => resolveArgs b s u q ∧ QConnOf.X86_64.Entry (b-1696) u q.lookup ∧
      QConnOf.X86_64.Run (b-1696) u q.lookup v
  | .create => createArgs b s u q ∧ StreamNew.X86_64.Boundary r (b-49520) u q.create ∧
      StreamNew.X86_64.Run r (b-49520) u v q.create
  | .reject => rejectArgs b s u q ∧ QReset.X86_64.Entry (b-1984) u (reset q) ∧
      QReset.X86_64.Run (b-1984) u (reset q) v
  | .bind => bindArgs b s u q ∧ QStreamBind.X86_64.Entry (b-1456) u q.binding ∧
      QStreamBind.X86_64.Run (b-1456) u q.binding v

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks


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

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

end Libp2p.QOpened.X86_64
