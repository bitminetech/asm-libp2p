import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Observations
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem belowEq (a b : Word) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a ≤ b) := by
  change (Cc.eval .b (Flags.sub .q a b f) || Cc.eval .e (Flags.sub .q a b f)) = _
  rw [PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,BitVec.le_def]
  bv_omega

def least (a b : Word) := if a ≤ b then a else b

theorem select (a b : Word) (f : Flags) :
    (if Cc.eval .a (Flags.sub .q a b f) then b else a) = least a b := by
  rw [PeerEvict.X86_64.above]
  simp [least,BitVec.le_def]
  split <;> split <;> bv_omega


end Libp2p.MplexEmit.X86_64
