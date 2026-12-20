import Proofs.RpcMsgRISCV64Filter
import Proofs.RpcMsgRISCV64Branch4
import Proofs.RpcMsgRISCV64Stage
import Proofs.RpcMsgRISCV64Start
import Models.RpcMsgRISCV64Decision
import Proofs.RpcMsgFree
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


theorem decideTopic (e : Boundary c p s) (h : At c p s t (c.base+388))
    (idx : (view p t).read64 (c.frame+464) = index c.a.q f) (safe : Untouched c.a (view p s) (view p t)) :
    ∃ u, Segment c.base c.caller t (decisionEvents c f) u ∧ (view p u) = (view p t) ∧
      (if index c.a.q f = -1 then At c p s u (c.base+992) else
        if c.a.q.topicFlags (index c.a.q f).toNat &&& 1 = 0 then At c p s u (c.base+992)
        else At c p s u (c.base+436) ∧ u.regs.get? .x10 = some (c.a.state)) := by
  obtain ⟨a,ra,ha,ma,a4⟩ := getIndex e h idx
  unfold decisionEvents
  by_cases miss : index c.a.q f = -1
  · obtain ⟨b,rb,hb,mb⟩ := missingYes e ha a4 miss
    rw [if_pos miss,List.append_nil]
    exact ⟨_,ra.append rb,mb.trans ma,by rw [if_pos miss];exact hb⟩
  rw [if_neg miss]
  obtain ⟨b,rb,hb,mb,b4⟩ := missingNo e ha a4 miss
  have tab := e.geometry.atHeader 1344 (by decide)
  obtain ⟨d,rd,hd,md,d0,d6⟩ := locateRow e hb (b4.trans a4) tab
    (by rw [mb,ma];exact (safe.wordAt tab).trans (initialData e).table)
  have row : d.regs.get? .x16 = some (c.a.topic (index c.a.q f).toNat) := by
    rw [d6]
    simp [Args.topic,word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm,BitVec.add_assoc]
  have bound := index_limit miss
  have fit : c.a.readWord (c.a.topic (index c.a.q f).toNat + 8) := by
    have span := e.geometry.table
    have lim := Args.access (a:=c.a) (p:=c.a.state) (n:=c.a.extent)
      (i:=c.a.q.table + (index c.a.q f).toNat*456 + 8) (by simp [Args.buffers]) (by omega)
    simpa only [Args.topic,word,BitVec.ofNat_add,BitVec.add_assoc] using lim
  obtain ⟨k,rk,hk,mk,k0,k7⟩ := inspectRow (y:=c.a.q.topicFlags (index c.a.q f).toNat) e hd d0 row fit
    (by rw [md,mb,ma];exact (safe.wordAt fit).trans ((initialData e).topicFlags _ bound))
  by_cases off : c.a.q.topicFlags (index c.a.q f).toNat &&& 1 = 0
  · obtain ⟨u,ru,hu,mu⟩ := inactiveYes e hk k7 off
    exact ⟨_,(ra.append rb).append ((rd.append rk).append ru),by rw [mu,mk,md,mb,ma],
      by rw [if_neg miss,if_pos off];exact hu⟩
  · obtain ⟨u,ru,hu,mu,u0⟩ := inactiveNo e hk k7 off
    exact ⟨_,(ra.append rb).append ((rd.append rk).append ru),by rw [mu,mk,md,mb,ma],
      by rw [if_neg miss,if_neg off];exact ⟨hu,u0.trans k0⟩⟩

theorem inspectSigning (e : Boundary c p s) (h : At c p s t (c.base+436)) (state : t.regs.get? .x10 = some (c.a.state))
    (fieldsAt : Contents c.a.q c.frame (view p t) pos f) (safe : Untouched c.a (view p s) (view p t)) :
    ∃ u, Segment c.base c.caller t (inspectSigningEvents c f) u ∧ (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧ (if invalid c.a.q f then At c p s u (c.base+456) else At c p s u (c.base+548)) := by
  obtain ⟨a,ra,ha,ma,a0,a4⟩ := readFlag e h state fieldsAt.flag
  unfold inspectSigningEvents
  by_cases sign : f.signing = 0
  · rw [if_pos sign]
    obtain ⟨b,rb,hb,mb,b0⟩ := signedFieldNo e ha a4 sign
    have lim := e.geometry.atHeader 696 (by decide)
    obtain ⟨k,rk,hk,mk,k0,k4,k5⟩ := readLimit (x:=word f.payload.size) e hb (b0.trans a0)
      (by rw [mb,ma];exact fieldsAt.dataLen) lim (by rw [mb,ma];exact (safe.wordAt lim).trans (initialData e).limit)
    by_cases fits : word f.payload.size ≤ c.a.q.limit
    · obtain ⟨u,ru,hu,mu,u0⟩ := smallDataYes e hk k5 k4 fits
      exact ⟨_,(ra.append rb).append (rk.append ru),by rw [mu,mk,mb,ma],u0.trans k0,
        by rw [if_neg (by simp [invalid,sign,fits])];exact hu⟩
    · obtain ⟨u,ru,hu,mu,u0⟩ := smallDataNo e hk k5 k4 (by change ¬ (word f.payload.size).toNat ≤ c.a.q.limit.toNat at fits;exact Nat.lt_of_not_ge fits)
      exact ⟨_,(ra.append rb).append (rk.append ru),by rw [mu,mk,mb,ma],u0.trans k0,
        by rw [if_pos (by simp [invalid,sign,fits])];exact hu⟩
  · rw [if_neg sign,List.append_nil]
    obtain ⟨b,rb,hb,mb,b0⟩ := signedFieldYes e ha a4 sign
    exact ⟨_,ra.append rb,mb.trans ma,b0.trans a0,by rw [if_pos (show invalid c.a.q f from Or.inl sign)];exact hb⟩

end Libp2p.RpcMsg.RISCV64
