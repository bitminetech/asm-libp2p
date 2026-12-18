import Models.ScoreDecayARM64Trace

namespace Libp2p.ScoreDecay.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)

def localBytes (s : State) := Contains (frame s) 16
def scratch (s : State) (a : Word) := localBytes s a
def edited (s : State) (q : Request) (p : Word) :=
  ∃ j, Slot q j ∧ Contains (ptr s+word j.counter) 8 p
def owned (s : State) (q : Request) (p : Word) := scratch s p ∨ edited s q p
def view (s : State) (m : Memory) : Store := fun n => m.read64 (ptr s+word n)

def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧ ∀ a, ¬owned s q a → t.mem.cells a = s.mem.cells a


def Args (b : Word) (s t : State) (q : Request) (e : Edge) (j : Job) : Prop :=
  Footprint s t q ∧ t.pc = decayBase b ∧ t.status = .Running ∧ t.sp = frame s ∧
  t.readReg64 .lr = resume b e ∧ t.readReg64 .x0 = ptr s+word j.counter ∧
  t.readReg64 .x1 = ptr s+word j.factor ∧ t.readReg64 .x2 = ptr s+976

def Preserved (s t : State) :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧ t.trace = s.trace ∧
  (∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, i ∉ [0#5,1#5,2#5,3#5] → t.readVReg128 i = s.readVReg128 i)

structure Boundary (b : Word) (s : State) (q : Request) (v : Store) : Prop where
  code : HasImage b s.mem
  extent : 48 ≤ b.toNat ∧ b.toNat + 228 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 16 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 16 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 57, s.readReg64 .lr ≠ b+word (4 * i.val)
  separate : ∀ a, owned s q a → ¬Contains b 228 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  exclusion : ∀ a, scratch s a ∨ Contains (ptr s) q.extent a →
    ¬Contains b 228 a ∧ ¬Contains (decayBase b) 44 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  valid : Valid q
  fields : Snapshot q v (view s s.mem)
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a
  loader : ∀ e : Edge, e.ok q → ∀ j ∈ e.work q, ∀ t, Args b s t q e j →
    Decay.ARM64.Entry (decayBase b) t

structure Child (b : Word) (s : State) (e : Edge) (j : Job) (v : Store) (u w : State) : Prop where
  entry : Decay.ARM64.Entry (decayBase b) u
  arg0 : u.readReg64 .x0 = ptr s+word j.counter
  arg1 : u.readReg64 .x1 = ptr s+word j.factor
  arg2 : u.readReg64 .x2 = ptr s+976
  back : u.readReg64 .lr = resume b e
  counter : Decay.ARM64.counter u = v j.counter
  factor : Decay.ARM64.factor u = v j.factor
  threshold : Decay.ARM64.threshold u = v 976
  run : Decay.ARM64.Run (decayBase b) u w

def Piece (b : Word) (s : State) (q : Request) (e : Edge) (v : Store) (t u : State) : Prop :=
  ∃ m, Segment b t (traceAt b (ptr s) (frame s) q e) m ∧
    match e.work q with
    | [] => m = u
    | [j] => Child b s e j v m u
    | _ => False

def Run (b : Word) (s : State) (q : Request) (v : Store) (t : State) :=
  Chain q decay (Piece b s q) v s t (route q)

end Libp2p.ScoreDecay.ARM64
