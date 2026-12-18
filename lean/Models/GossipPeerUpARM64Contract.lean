import Models.GossipPeerUpARM64Segments

namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def invoke (s : State) (back key third : Word) (m : Memory) : State :=
  let t := ({s with mem := m, sp := frame s} : State)
  let t := (t.writeReg64 .x29 (frame s)).writeReg64 .lr back
  (t.writeReg64 .x1 key).writeReg64 .x2 third

def lookupMem (s : State) (q : Request) :=
  reset Memory.write64 (ptr s) q (saved s q)

def descriptor (_b : Word) (s : State) (q : Request) (m : Memory) :=
  let m := Memory.write64 (m) (frame s+48) (ring q)
  let m := Memory.write64 m (frame s+56) (word (bytes q))
  let m := Memory.write64 m (frame s+64) 0
  Memory.write64 m (frame s+72) (word (bytes q))

def wipeMem (b : Word) (s : State) (q : Request) :=
  descriptor b s q (lookupMem s q)

def cleared (b : Word) (s : State) (q : Request) :=
  Zero.ARM64.storeMany true (bytes q / 8) (wipeMem b s q) (ptr s+ring q)

def pack (s : State) (q : StreamOpen.Request) (m : Memory) :=
  let m := Memory.write64 m (frame s+48) (StreamOpen.conn q)
  let m := Memory.write64 m (frame s+56) q.target
  let m := Memory.write64 m (frame s+64) q.tag
  let m := Memory.write64 m (frame s+72) q.list
  Memory.write64 m (frame s+80) q.count

def attemptMem (b : Word) (s : State) (q : Request) := pack s q.stream (cleared b s q)

def resolveMem (b : Word) (s : State) (q : Request) :=
  StreamOpen.ARM64.result (b+49568) (invoke s (b+204) (frame s+48) (frame s+88) (pack s q.stream (cleared b s q))) q.stream

def resolved (b : Word) (s : State) (q : Request) := Memory.write64 (resolveMem b s q) (frame s+96) (indexOf q)

def result (b : Word) (s : State) (q : Request) :=
  reference Memory.write64
    (fun m dest n => Zero.ARM64.storeMany true (n / 8) (descriptor b s q m) dest)
    (fun m stream =>
      let u := StreamOpen.ARM64.result (b+49568) (invoke s (b+204) (frame s+48) (frame s+88) (pack s stream m)) stream
      if opened q = 0 then u else Memory.write64 (u) (frame s+96) (indexOf q))
    (ptr s) q (saved s q)

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  fp : t.readReg64 .x29 = frame s
  mem : t.mem = m

def lookupArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-3840) (b+64) (ptr s) (arg s) (lookupMem s q) ∧
    out u = (frame s+48)

def wipeArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-55696) (b+112) (frame s+56) (ptr s+ring q) (wipeMem b s q)

def attemptArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b+49568) (b+204) (ptr s) (frame s+48) (attemptMem b s q) ∧
    out u = (frame s+88)

def resolveArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-22880) (b+228) (ptr s) (frame s+88) (resolveMem b s q) ∧
    out u = (frame s+96)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 55696 ≤ b.toNat ∧ b.toNat + 50012 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 1392 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 112 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 65, s.readReg64 .lr ≠ b+word (4 * i.val)
  inputSpan : (arg s).toNat + 8 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 260 a ∧ ¬Contains (arg s) 8 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  privateStack : ∀ a, nested s a →
    ¬scratch s a ∧ ¬Contains (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 8 → s.mem.canRead (arg s+word i) 8 = true
  ringInside : ∀ x, Contains (ptr s+ring q) (bytes q) x → Contains (ptr s) q.extent x
  peerInside : ∀ x, Contains (ptr s+peer q) 184 x → Contains (ptr s) q.extent x
  resetFields : Memory.read64 (lookupMem s q) (ptr s+1176) = word q.width
  clearedFields : Inputs (Memory.read64 (cleared b s q)) (ptr s) (arg s) q
  streamTable : opened q ≠ 0 → Memory.read64 (resolveMem b s q) (ptr s+1312) =
    word q.stream.table.streams.offset
  attemptSpace : ∀ u, attemptArgs b s u q → ∀ x, StreamOpen.ARM64.owned u q.stream x →
    edits s q x ∨ Contains (frame s+88) 8 x
  lookupEntry : ∀ u, lookupArgs b s u q → DwRing.ARM64.Entry (b-3840) u
  wipeEntry : ∀ u, wipeArgs b s u q → Zero.ARM64.Entry (b-55696) u (bytes q)
  attemptEntry : ∀ u, attemptArgs b s u q → StreamOpen.ARM64.CallBoundary (b+49568) u q.stream
  resolveEntry : opened q ≠ 0 → ∀ u, resolveArgs b s u q → StreamIndex.ARM64.Entry (b-22880) u

inductive Block where
  | code (path : List (Fin 65))
  | lookup | wipe | attempt | resolve

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .lookup => lookupArgs b s u q ∧ DwRing.ARM64.Entry (b-3840) u ∧
      DwRing.ARM64.Run (b-3840) u v ∧
      VarintLength.ARM64.StepsN (DwRing.ARM64.program (b-3840)) DwRing.ARM64.path.length u v
  | .wipe => wipeArgs b s u q ∧ Zero.ARM64.Entry (b-55696) u (bytes q) ∧
      Zero.ARM64.Serial (b-55696) u v
  | .attempt => attemptArgs b s u q ∧ StreamOpen.ARM64.CallBoundary (b+49568) u q.stream ∧
      StreamOpen.ARM64.Run (b+49568) u v q.stream
  | .resolve => resolveArgs b s u q ∧ StreamIndex.ARM64.Entry (b-22880) u ∧
      StreamIndex.ARM64.Run (b-22880) u v ∧
      VarintLength.ARM64.StepsN (StreamIndex.ARM64.program (b-22880)) StreamIndex.ARM64.path.length u v

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks

def route (q : Request) : List Block :=
  [.code savePath,.lookup,.code preparePath,.wipe,.code planPath,.code submitPath,.attempt,
    .code inspectPath] ++ (if opened q = 0 then [] else [.code resolvePath,.resolve,.code publishPath]) ++
    [.code finishPath]

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

end Libp2p.GossipPeerUp.ARM64
