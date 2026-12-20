import Proofs.RpcSubRISCV64Invoke2
import Models.RpcSubRISCV64Leave
import Proofs.MeshRemoveRISCV64Equal
import Proofs.RpcSubRow
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {i : Nat}

theorem offset {b : Word} {n : Nat} (h : (Region.mk b n).Contains x) :
    covers b n x := by
  change b.toNat ≤ x.toNat ∧ x.toNat < b.toNat+n at h
  refine ⟨x.toNat-b.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [word,BitVec.toNat_add,BitVec.toNat_ofNat]
  have small := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat-b.toNat < 2^64 by omega),
    Nat.add_sub_of_le h.1,Nat.mod_eq_of_lt small]

theorem privateStack (h : (c.leave i).stackBytes x) : c.nested x := by
  rcases h with hl|hr
  · have k : covers (c.frame-32) 32 x := offset hl
    apply covers.slice (i:=4064) (n:=32) _ (by decide)
    simpa only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using k
  · have k : covers (c.frame-32-48) 48 x := offset hr
    apply covers.slice (i:=4016) (n:=48) _ (by decide)
    simpa [word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using k


theorem removeBytes (r : Row c.a i) (w : MeshRemove.RISCV64.Call.owned (c.leave i) x) :
    c.nested x ∨ c.a.writes x := by
  rcases w with hl|⟨a,ha,j,hj,eq⟩|hr
  · exact .inl (privateStack (c:=c) (i:=i) (.inl hl))
  · rcases ha with rfl|rfl|rfl
    · exact .inr (r.editCell _ ⟨j,hj,eq⟩)
    · exact .inr (r.edit 288 (by decide) _ ⟨j,hj,eq⟩)
    · exact .inr (.inl (r.cell _ (covers.slice (i:=40) (n:=8) ⟨j,hj,eq⟩ (by decide))))
  · exact .inl (privateStack (c:=c) (i:=i) (.inr hr))

theorem afterRemoval (e : Boundary c p s)
    (post : MeshRemove.RISCV64.Value (c.leave i) p t u) :
    Untouched c.a (MeshRemove.update .riscv64 (c.a.q.membership i) Arm64.Memory.write64 (c.a.sub i) (c.a.topic i) (view p t)) (view p u) := by
  have moved : view p (MeshRemove.RISCV64.result (c.leave i) p t) =
      MeshRemove.update .riscv64 (c.a.q.membership i) Arm64.Memory.write64 (c.a.sub i)
        (c.a.topic i) (view p t) := by
    simp only [MeshRemove.RISCV64.result,Call.leave,MeshRemove.update,ScoreMeshLeave.applyUpdate,
      show MeshRemove.RISCV64.storeWord p = storeWord p from rfl]
    split <;> simp only [writeView e]
  rw [← moved]
  intro x hx
  apply asByte e
  apply post.1
  intro y hy eq
  rw [e.flat] at eq
  subst y
  exact e.stackApart _ (nestedStack (privateStack hy)) hx

end Libp2p.RpcSub.RISCV64
