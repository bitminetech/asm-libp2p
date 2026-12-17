import Models.OnAcceptedARM64Segments

namespace Libp2p.OnAccepted.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def ins (s : State) := (saved s).write64 (frame s+32) (out s)
def flag (s : State) := (ins s).write64 (frame s+40) 0
def prepared (s : State) (q : Request) := (flag s).write64 (frame s+48) q.allocation.now
def called (b : Word) (s : State) (q : Request) :=
  let t := ((s.setMem (prepared s q)).writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
  let t := (t.writeReg64 .x1 (frame s+40)).writeReg64 .x2 (frame s+56)
  (t.writeReg64 .lr (b+36)).setPC (b+12368)
def allocated (b : Word) (s : State) (q : Request) :=
  ConnNew.ARM64.result (called b s q) q.allocation
def release (b : Word) (s : State) (q : Request) (m : Memory) :=
  let f := frame s-32
  let n := (m.write64 f (frame s)).write64 (f+8) (b+224)
  ConnFree.reference Memory.write64 ConnFree.ARM64.zero32
    (fun w => w.write64 (f+16) q.release.heap.offset) (ptr s) q.release n
def configured (b : Word) (s : State) (q : Request) :=
  setup Memory.write64 (ptr s) q (allocated b s q)
def result (b : Word) (s : State) (q : Request) :=
  reference Memory.write64 (release b s q) (ptr s) (out s) q (allocated b s q)

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  fp : t.readReg64 .x29 = frame s
  mem : t.mem = m

def NewArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b+12368) (b+36) (ptr s) (frame s+40) (prepared s q) ∧ out u = frame s+56
def UndoArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-59264) (b+224) (ptr s) (frame s+56) (configured b s q)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 59264 ≤ b.toNat ∧ b.toNat + 16384 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (arg s) (out s) (clock s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 160 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 80 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 59, s.readReg64 .lr ≠ b+word (4 * i.val)
  eventSpan : (arg s).toNat + 56 ≤ 2^64
  stateSpan : (ptr s).toNat + q.allocation.heap.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 236 a ∧ ¬Contains (arg s) 56 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.allocation.heap.extent a
  stateRights : ∀ i, i+8 ≤ q.allocation.heap.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  clockApart : ∀ a, owned s q a → ¬Contains (clock s) 8 a
  actionSpan : (out s).toNat + q.size ≤ 2^64
  clockSpan : (clock s).toNat + 8 ≤ 2^64
  extraAlign : (out s).toNat % 8 = 0 ∧ (clock s).toNat % 8 = 0
  actionApart : ∀ a, scratch s a ∨ Contains (ptr s) q.allocation.heap.extent a →
    ¬Contains (out s) q.size a
  table : Memory.read64 s.mem (ptr s+1296) = word (OnAccepted.start q)
  clockR : s.mem.canRead (clock s) 8 = true
  eventR : ∀ i, i+8 ≤ 56 → s.mem.canRead (arg s+word i) 8 = true
  actions : ∀ i, i+8 ≤ q.size → s.mem.canRead (out s+word i) 8 = true ∧
    s.mem.canWrite (out s+word i) 8 = true
  allocateEntry : ∀ u, NewArgs b s u q → ConnNew.ARM64.CallBoundary (b+12368) u q.allocation
  releaseEntry : drop q → ∀ u, UndoArgs b s u q → ConnFree.ARM64.CallBoundary (b-59264) u q.release

inductive Block where
  | code (path : List (Fin 59))
  | allocate
  | free

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .allocate => NewArgs b s u q ∧ ConnNew.ARM64.CallBoundary (b+12368) u q.allocation ∧
      ConnNew.ARM64.Run (b+12368) u v q.allocation
  | .free => drop q ∧ UndoArgs b s u q ∧ ConnFree.ARM64.CallBoundary (b-59264) u q.release ∧
      ConnFree.ARM64.Run (b-59264) u v q.release

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks

def finish : List Block := [.code exitPath]
def route (q : Request) : List Block :=
  .code startPath :: .allocate :: .code resumePath ::
  if offset q = 0 then .code smallPath ::
    (if room q < 24 then finish else .code refusePath :: finish)
  else .code copyPath ::
    (if room q < 32 then .code undoPath :: .free :: finish else .code adoptPath :: finish)

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

def Agrees (b : Word) (s t : State) (q : Request) :=
  ptr t = 0 ∧ t.mem = result b s q

end Libp2p.OnAccepted.ARM64
