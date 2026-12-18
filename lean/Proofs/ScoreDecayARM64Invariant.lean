import Proofs.ScoreDecayARM64Memory
namespace Libp2p.ScoreDecay.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

structure Frame (s : State) (q : Request) (t : State) (w : Store) : Prop where
  stable : Stable (Rest s q) (pair s) t.mem
  data : Snapshot q w (view s t.mem)
  running : t.status = .Running
  fp : t.readReg64 .x29 = frame s
  output : t.trace = s.trace
  kept : ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29 → i ≠ 30 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)
  vectors : ∀ i : BitVec 5, i ∉ [0#5,1#5,2#5,3#5] → t.readVReg128 i = s.readVReg128 i

def location (b : Word) : Spot → Word
  | .outer _ => b+32
  | .inner _ _ => b+60
  | .first _ _ => b+92
  | .mesh _ _ => b+108
  | .fail _ _ => b+124
  | .invalid _ _ => b+140
  | .next _ _ => b+156
  | .after _ => b+188
  | .advance _ => b+204
  | _ => b

def cursor (s : State) (q : Request) (t : State) (i j : Nat) :=
  t.readReg64 .x3 = ptr s ∧ t.readReg64 .x4 = ptr s+word (peer q i) ∧
  t.readReg64 .x5 = word (q.peerCount-i) ∧ t.readReg64 .x8 = ptr s+word (row q i j)

def registers (s : State) (q : Request) (t : State) : Spot → Prop
  | .entry | .done => True
  | .outer i => cursor s q t i 0
  | .advance i | .after i => cursor s q t i q.topicCount
  | .inner i j | .first i j | .mesh i j | .fail i j | .invalid i j | .next i j =>
    cursor s q t i j ∧ t.readReg64 .x6 = ptr s+word (topic q j) ∧
    t.readReg64 .x7 = word (q.topicCount-j)

def Ready (b : Word) (s : State) (q : Request) (t : State) (z : Spot) :=
  t.pc = location b z ∧ t.sp = frame s ∧ registers s q t z

def Final (s : State) (q : Request) (t : State) (w : Store) :=
  t.readReg64 .x0 = 0 ∧ Preserved s t ∧ Footprint s t q ∧ Snapshot q w (view s t.mem)

def Inv (b : Word) (s : State) (q : Request) (v : Store) (z : Spot) (t : State) (w : Store) :=
  match z with
  | .entry => s = t ∧ w = v
  | .done => Final s q t w
  | _ => Frame s q t w ∧ Ready b s q t z

def Prepared (b : Word) (s : State) (q : Request) (e : Edge) (j : Job) (t : State) :=
  t.pc = decayBase b ∧ t.sp = frame s ∧
  t.readReg64 .lr = resume b e ∧
  t.readReg64 .x0 = ptr s+word j.counter ∧
  t.readReg64 .x1 = ptr s+word j.factor ∧
  t.readReg64 .x2 = ptr s+976 ∧
  registers s q t (e.dst q)

theorem foot (d : Frame s q t w) : Footprint s t q :=
  ⟨(allChanges d.stable).1,(allChanges d.stable).2.2.2⟩

theorem readyCall {k : Edge} {j : Job} (d : Frame s q t w) (h : Prepared b s q k j t) :
    Args b s t q k j :=
  ⟨foot d,h.1,d.running,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

end Libp2p.ScoreDecay.ARM64
