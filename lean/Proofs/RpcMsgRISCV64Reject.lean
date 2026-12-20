import Proofs.RpcMsgRISCV64Penalty
import Proofs.RpcMsgRISCV64Branch4
import Proofs.RpcMsgRISCV64Search
import Proofs.RpcMsgRISCV64Start
import Models.RpcMsgRISCV64Rejection
import Proofs.RpcMsgChanged
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem reject (e : Boundary c p s) (env : InvalidEnvironment c p s) (h : At c p s t (c.base+456))
    (state : t.regs.get? .x10 = some (c.a.state)) (safe : Untouched c.a (view p s) (view p t))
    (idx : (view p t).read64 (c.frame+464) = index c.a.q f) (hit : index c.a.q f ≠ -1) :
    ∃ u es, Rejection c p f t u es ∧ At c p s u (c.base+992) ∧
      Untouched c.a (ScoreInvalid.reference .riscv64 Arm64.Memory.write64 c.a.state (score c.a.q (index c.a.q f).toNat) (view p s)) (view p u) := by
  have rd := Args.firstWord (a:=c.a) (p:=c.a.input) (n:=24) (by simp [Args.buffers]) (by decide)
  obtain ⟨a,ra,ha,ma,a0,a1⟩ := scoreArgs e h state rd
    ((safe.wordAt rd).trans (initialData e).peer) idx
  obtain ⟨b,rb,hb,site,sb,beyond⟩ := toInvalid e ha a0 a1
  have same : Untouched c.a (view p s) (view p b) := by
    apply Untouched.trans _ sb
    rw [ma]
    exact (((safe.trans ((workspace e).write _ 96 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 104 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 112 (by decide) (by decide) (by decide) _))
  have input : ScoreInvalid.Inputs (view p b).read64 c.a.state (c.frame+96)
      (score c.a.q (index c.a.q f).toNat) := by
    apply scoreInputs e.geometry (initialData e) same hit
    · refine (shield e beyond 96 ⟨96,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
      change (view p a).read64 (c.frame+96) = _
      rw [ma,readAt _ c.frame 112 96 _ (by decide) (by decide) (by decide),readAt _ c.frame 104 96 _ (by decide) (by decide) (by decide),RandomBlock.store_load] <;> rfl
    · refine (shield e beyond 104 ⟨104,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
      change (view p a).read64 (c.frame+104) = _
      rw [ma,readAt _ c.frame 112 104 _ (by decide) (by decide) (by decide),RandomBlock.store_load] <;> rfl
    · refine (shield e beyond 112 ⟨112,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
      change (view p a).read64 (c.frame+112) = _
      rw [ma,RandomBlock.store_load] <;> rfl
  obtain ⟨d,es,run,hd,md⟩ := penalize e env _ (index_limit hit) hb site input
  obtain ⟨u,ru,hu,mu⟩ := rejectedYes e hd
  refine ⟨_,es,⟨⟨b,d,ra.append rb,run,ru⟩⟩,hu,?_⟩
  rw [mu,md]
  exact same.score _ _

end Libp2p.RpcMsg.RISCV64
