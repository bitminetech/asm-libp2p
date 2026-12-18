import Models.OnOpenStreamARM64Segments

namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def invoke (s : State) (back key third : Word) (m : Memory) : State :=
  let t := ({s with mem := m, sp := frame s} : State)
  let t := (t.writeReg64 .x29 (frame s)).writeReg64 .lr back
  (t.writeReg64 .x1 key).writeReg64 .x2 third

local instance : Peer.ARM64.Placement := peerPlacement

def looked (b : Word) (s : State) (q : Request) :=
  Peer.ARM64.finalMemory (invoke s (b+40) (arg s+16) (frame s+72) (saved s)) q.peers

def connected (b : Word) (s : State) (q : Request) :=
  Memory.write64 (looked b s q) (frame s+48) (conn q)

def allocMem (b : Word) (s : State) (q : Request) :=
  let m := Memory.write64 (connected b s q) (frame s+40) (4)
  let m := Memory.write64 m (frame s+64) (word q.count)
  let m := Memory.write64 m (frame s+80) (word (bytes q))
  m

def allocate (b : Word) (s : State) (q : Request) :=
  HeapAlloc.expected Memory.write64 (ptr s) (frame s+56) q.heap (allocMem b s q)

def copyMem (b : Word) (s : State) (q : Request) :=
  let m := Memory.write64 (allocate b s q) (frame s+88) (word (bytes q))
  let m := Memory.write64 m (frame s+112) (word (bytes q))
  let m := Memory.write64 m (frame s+72) (0)
  let m := Memory.write64 m (frame s+96) (0)
  let m := Memory.write64 m (frame s+104) (0)
  m

def Copied (b : Word) (s : State) (q : Request) (m : Memory) :=
  Copy.ARM64.Shadow m (Copy.runJob (Copy.ARM64.byteView (copyMem b s q))
    (copyJob q) (arg s+40).toNat (ptr s+allocation q).toNat).2 ∧
  (∀ x, m.perm x = s.mem.perm x) ∧
  (∀ x n, (copyMem b s q).canRead x n = true → m.canRead x n = true) ∧
  (∀ x, ¬Contains (ptr s) q.extent x → m.cells x = (copyMem b s q).cells x)

def pack (s : State) (q : StreamOpen.Request) (m : Memory) :=
  let m := Memory.write64 (m) (frame s+72) (StreamOpen.conn q)
  let m := Memory.write64 m (frame s+80) (q.target)
  let m := Memory.write64 m (frame s+88) (q.tag)
  let m := Memory.write64 m (frame s+96) (q.list)
  let m := Memory.write64 m (frame s+104) (q.count)
  m

def attempt (b : Word) (s : State) (m : Memory) (stream : StreamOpen.Request) :=
  StreamOpen.ARM64.result (b+7168) (invoke s (b+264) (frame s+72) (frame s+112) (pack s stream m)) stream

def notice (s : State) (m : Memory) :=
  let m := Memory.write64 (m) (frame s+72) (32)
  let m := Memory.write64 m (frame s+80) (12)
  m

def reserved (_b : Word) (s : State) (q : Request) (m : Memory) :=
  ActionReserve.appendRecord Memory.write64 (out s) (action q) (notice s m)

def report (_b : Word) (s : State) (q : Request) (m : Memory) (why : Word) :=
  failure Memory.write64 (out s) q why (notice s m)

def result (b : Word) (s : State) (q : Request) (copied : Memory) :=
  reference (fun m heap => HeapAlloc.expected Memory.write64 (ptr s) (frame s+56) heap
      (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+40) 4) (frame s+64) (word q.count)) (frame s+80) (word (bytes q))))
    (fun _ _ => copied) (attempt b s) (report b s q) q
    (if peer q = 0 then looked b s q else connected b s q)

def Matches (b : Word) (s t : State) (q : Request) :=
  ∃ m, (selected q → Copied b s q m) ∧ t.mem = result b s q m

def Pending (b : Word) (s : State) (q : Request) (m : Memory) : Prop :=
  if peer q = 0 then m = looked b s q
  else if phase q ≠ 6 then m = connected b s q
  else if allocation q = 0 then m = allocate b s q
  else ∃ a, Copied b s q a ∧ m = attempt b s a q.stream

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  fp : t.readReg64 .x29 = frame s
  mem : t.mem = m

def lookupArgs (b : Word) (s u : State) :=
  AtCall s u (b-96016) (b+40) (ptr s) (arg s+16) (saved s) ∧
    out u = (frame s+72)

def allocateArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-656) (b+144) (ptr s) (frame s+80) (allocMem b s q) ∧
    out u = (frame s+56)

def copyArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-98288) (b+204) (frame s+72) (arg s+40) (copyMem b s q) ∧
    out u = (ptr s+allocation q)

def attemptArgs (b : Word) (s u : State) (q : Request) (m : Memory) :=
  AtCall s u (b+7168) (b+264) (ptr s) (frame s+72) (pack s q.stream m) ∧
    out u = (frame s+112)

def notifyArgs (b : Word) (s u : State) (m : Memory) :=
  AtCall s u (b-96512) (b+300) (out s) (frame s+72) (notice s m)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 98288 ≤ b.toNat ∧ b.toNat + 7612 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) (out s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 1408 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 128 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 90, s.readReg64 .lr ≠ b+word (4 * i.val)
  inputSpan : (arg s).toNat + (40+bytes q) ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 360 a ∧ ¬Contains (arg s) (40+bytes q) a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  privateStack : ∀ a, nested s a →
    ¬scratch s a ∧ ¬Contains (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 40+bytes q → s.mem.canRead (arg s+word i) 8 = true
  actionSpan : (out s).toNat + q.capacity ≤ 2^64
  actionAlign : (out s).toNat % 8 = 0
  actionSeparate : ∀ x, Contains (out s) q.capacity x →
    ¬scratch s x ∧ ¬Contains (ptr s) q.extent x ∧ ¬nested s x
  actionAccess : ∀ i, i+8 ≤ q.capacity → s.mem.canRead (out s+word i) 8 = true ∧
    s.mem.canWrite (out s+word i) 8 = true
  checked : Checked (Memory.read64 s.mem) s.mem.read8 (arg s) q
  attemptSpace : ∀ u m, Copied b s q m → attemptArgs b s u q m →
    ∀ x, StreamOpen.ARM64.owned u q.stream x → edits s q x ∨ Contains (frame s+112) 8 x
  lookupEntry : ∀ u, lookupArgs b s u → Peer.ARM64.Entry (b-96016) u q.extent q.peers
  allocateEntry : online q → ∀ u, allocateArgs b s u q → HeapAlloc.ARM64.CallBoundary (b-656) u q.heap
  copyEntry : selected q → ∀ u, copyArgs b s u q → Copy.ARM64.Entry (b-98288) u (bytes q) (bytes q)
  attemptEntry : selected q → ∀ u m, Copied b s q m → attemptArgs b s u q m → StreamOpen.ARM64.CallBoundary (b+7168) u q.stream
  notifyEntry : failed q → ∀ u m, Pending b s q m →
    notifyArgs b s u m → ShellEvent.ARM64.CallBoundary (b-96512) u (action q)

inductive Block where
  | code (path : List (Fin 90))
  | lookup | allocate | copy | attempt | notify

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .lookup => lookupArgs b s u ∧ Peer.ARM64.Entry (b-96016) u q.extent q.peers ∧
      Peer.ARM64.Run (b-96016) u q.peers v
  | .allocate => allocateArgs b s u q ∧ HeapAlloc.ARM64.CallBoundary (b-656) u q.heap ∧
      HeapAlloc.ARM64.Run (b-656) u v q.heap
  | .copy => selected q ∧ copyArgs b s u q ∧ Copy.ARM64.Entry (b-98288) u (bytes q) (bytes q) ∧
      Copy.ARM64.Serial (b-98288) u v
  | .attempt => ∃ m, attemptArgs b s u q m ∧ StreamOpen.ARM64.CallBoundary (b+7168) u q.stream ∧
      StreamOpen.ARM64.Run (b+7168) u v q.stream
  | .notify => ∃ m, notifyArgs b s u m ∧ ShellEvent.ARM64.CallBoundary (b-96512) u (action q) ∧
      ActionReserve.ARM64.Run (b-96512) u v (action q)

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks


def failureRoute (q : Request) : List Block :=
  [.code requestPath,.notify,.code checkRoomPath] ++
  (if ShellEvent.Fits (action q) then [.code reportPath] else []) ++ [.code finishPath]

def streamRoute (q : Request) : List Block :=
  [.code prepareCopyPath,.copy,.code submitPath,.attempt,.code inspectOpenPath] ++
  (if opened q = 0 then failureRoute q else [.code finishPath])

def heapRoute (q : Request) : List Block :=
  [.code preparePath,.allocate,.code reservePath] ++
  (if allocation q = 0 then failureRoute q else streamRoute q)

def route (q : Request) : List Block :=
  [.code savePath,.lookup,.code checkPath] ++
  (if peer q = 0 then failureRoute q else
    .code inspectPath :: (if phase q ≠ 6 then failureRoute q else heapRoute q))

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

end Libp2p.OnOpenStream.ARM64
