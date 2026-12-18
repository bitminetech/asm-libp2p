import Proofs.ScoreDecayARM64Invoke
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

theorem metaRead (e : Boundary b s q v) (st : Stable (owned s q) s.mem t.mem)
    (snap : Snapshot q w (view s t.mem)) {n : Nat} {value : Word} (field : Meta q n value) :
    Memory.read64 t.mem (ptr s+word n) = value ∧
    t.mem.canRead (ptr s+word n) 8 = true :=
  ⟨snap.control field,st.2.1 _ _ (e.stateRights n (e.valid.control field).2).1⟩

def Same (t u : State) :=

  u.status = .Running ∧ u.trace = t.trace ∧
  (∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29 → i ≠ 30 →
    u.readReg64 (.gpr i) = t.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, u.readVReg128 i = t.readVReg128 i)

theorem keep {t u : State} (d : Frame s q t w)
    (h : Same t u) (fp : u.readReg64 .x29 = frame s) (mem : u.mem = t.mem) :
    Frame s q u w :=
  ⟨mem.symm ▸ d.stable,mem.symm ▸ d.data,h.1,fp,h.2.1.trans d.output,
    fun i hi h1 h2 => (h.2.2.1 i hi h1 h2).trans (d.kept i hi h1 h2),
    fun i hi => (h.2.2.2 i).trans (d.vectors i hi)⟩

def Progress (b : Word) (s : State) (q : Request) (v : Store) (k : Edge) :=
  k.ok q → ∀ t w, Inv b s q v (k.src q) t w →
    ∃ u, Piece b s q k w t u ∧ Inv b s q v (k.dst q) u (k.update q decay w)

end Libp2p.ScoreDecay.ARM64
