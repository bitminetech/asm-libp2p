import Proofs.StreamProposeARM64Memory
namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}
open StreamQueue (Bytes Clear)
open StreamQueue.ARM64 (self weaken keep wordStable byteStable)

def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29 → i ≠ 30 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)
def Fixed (s t : State) := t.status = .Running ∧ t.sp = frame s ∧
  ambient t = ambient {s with sp := frame s} ∧ Kept s t

theorem indexWord (q : Request) :
    word q.index * 136 + word q.proposals = word q.entry := by
  simp only [word,Request.entry,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem nonzero (v : Valid q) (h : q.proposals ≠ 0) : word q.proposals ≠ 0 := by
  have := v.list
  intro x
  have := congrArg BitVec.toNat x
  simp [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt v.list] at this
  contradiction

end Libp2p.StreamPropose.ARM64
