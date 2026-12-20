import Proofs.YamuxFrameRISCV64Paths
import Proofs.YamuxFrameRISCV64Pings
import Proofs.YamuxFrameRISCV64Branch5
import Proofs.YamuxFrameRISCV64Branch6
import Proofs.YamuxFrameRISCV64Branch7
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem inConnection (e : Boundary c p s) (j : Nat) (fit : j+8 ≤ 1680) (x : Word)
    (hx : covers (c.a.connection + word j) 8 x) : covers c.a.state c.a.extent x :=
  (hx.slice fit).slice e.geometry.valid

theorem enqueueRoute (e : Boundary c p s)
    (v : version c.a.q = 0) (k : kind c.a.q = pingKind)
    (syn : flags c.a.q &&& synBit ≠ 0) (space : ¬4 ≤ c.a.q.count.toNat)
    (h : At c p s t (c.base+848)) (old : Untouched c.a (view p s) (view p t))
    (t4 : t.regs.get? .x14 = some (c.a.connection)) (t5 : t.regs.get? .x15 = some (amount c.a.q)) (t6 : t.regs.get? .x16 = some (c.a.q.count)) :
    ∃ u, Segment c.base c.caller t (enqueueEvents c) u ∧ At c p s u (c.base+1000) ∧
      (result c p s).2 (project c.a (view p u)) := by
  have no : ¬version c.a.q ≠ 0 := fun nz => nz v
  have room := not_or.mpr ⟨syn,space⟩
  have prev : initial c.a (view p s) (project c.a (view p t)) := funext fun x => (old x.val x.property).symm
  simp only [result,reference,if_neg no,if_pos k,ping,if_neg room,enqueueEvents]
  by_cases lo : c.a.q.count.toNat < 2
  · obtain ⟨a,ra,ha,ma,a4,a5,a6⟩ := upperNo e h t6 lo
    by_cases even : c.a.q.count = 0
    · obtain ⟨b,rb,hb,mb,b4,b5,b6⟩ := oddFirstNo e ha (a6.trans t6) even
      obtain ⟨d,rd,hd,md,d4,d6⟩ := ping0 e hb (b4.trans (a4.trans t4)) (b5.trans (a5.trans t5))
        (b6.trans (a6.trans t6)) (inConnection e 1504 (by decide))
        (by rw [mb,ma];exact (protectData e old (.stateWord (inConnection e 1504 (by decide)))).trans (initialData e).low)
      obtain ⟨f,rf,hf,mf,f4,f6⟩ := firstQueuedYes e hd
      obtain ⟨g,rg,hg,mg⟩ := bumpCount e hf (f4.trans d4) (f6.trans d6)
      obtain ⟨u,ru,hu,mu⟩ := afterPingYes e hg
      have parity : (c.a.q.count != 0) = false := by simp [even] <;> exact even
      simp only [if_pos lo,if_pos even,parity]
      refine ⟨u,((ra.append (rb.append (rd.append rf))).append rg).append ru,hu,?_⟩
      rw [mu,mg,mf,md,mb,ma]
      exact ⟨_,⟨_,prev,rfl⟩,rfl⟩
    · obtain ⟨b,rb,hb,mb,b4,b5,b6⟩ := oddFirstYes e ha (a6.trans t6) even
      obtain ⟨d,rd,hd,md,d4,d6⟩ := ping1 e hb (b4.trans (a4.trans t4)) (b5.trans (a5.trans t5))
        (b6.trans (a6.trans t6)) (inConnection e 1504 (by decide))
        (by rw [mb,ma];exact (protectData e old (.stateWord (inConnection e 1504 (by decide)))).trans (initialData e).low)
      obtain ⟨f,rf,hf,mf,f4,f6⟩ := secondQueuedYes e hd
      obtain ⟨g,rg,hg,mg⟩ := bumpCount e hf (f4.trans d4) (f6.trans d6)
      obtain ⟨u,ru,hu,mu⟩ := afterPingYes e hg
      have parity : (c.a.q.count != 0) = true := by simp [even] <;> exact even
      simp only [if_pos lo,if_neg even,parity]
      refine ⟨u,((ra.append (rb.append (rd.append rf))).append rg).append ru,hu,?_⟩
      rw [mu,mg,mf,md,mb,ma]
      exact ⟨_,⟨_,prev,rfl⟩,rfl⟩
  · obtain ⟨a,ra,ha,ma,a4,a5,a6⟩ := upperYes e h t6 (show 2#64 ≤ c.a.q.count from Nat.le_of_not_lt lo)
    by_cases even : c.a.q.count = 2
    · obtain ⟨b,rb,hb,mb,b4,b5,b6⟩ := oddLastNo e ha (a6.trans t6) even
      obtain ⟨d,rd,hd,md,d4,d6⟩ := ping2 e hb (b4.trans (a4.trans t4)) (b5.trans (a5.trans t5))
        (b6.trans (a6.trans t6)) (inConnection e 1512 (by decide))
        (by rw [mb,ma];exact (protectData e old (.stateWord (inConnection e 1512 (by decide)))).trans (initialData e).high)
      obtain ⟨f,rf,hf,mf,f4,f6⟩ := thirdQueuedYes e hd
      obtain ⟨g,rg,hg,mg⟩ := bumpCount e hf (f4.trans d4) (f6.trans d6)
      obtain ⟨u,ru,hu,mu⟩ := afterPingYes e hg
      have parity : (c.a.q.count != 2) = false := by simp [even] <;> exact even
      simp only [if_neg lo,if_pos even,parity]
      refine ⟨u,((ra.append (rb.append (rd.append rf))).append rg).append ru,hu,?_⟩
      rw [mu,mg,mf,md,mb,ma]
      exact ⟨_,⟨_,prev,rfl⟩,rfl⟩
    · obtain ⟨b,rb,hb,mb,b4,b5,b6⟩ := oddLastYes e ha (a6.trans t6) even
      obtain ⟨d,rd,hd,md,d4,d6⟩ := ping3 e hb (b4.trans (a4.trans t4)) (b5.trans (a5.trans t5))
        (b6.trans (a6.trans t6)) (inConnection e 1512 (by decide))
        (by rw [mb,ma];exact (protectData e old (.stateWord (inConnection e 1512 (by decide)))).trans (initialData e).high)
      obtain ⟨g,rg,hg,mg⟩ := bumpCount e hd d4 d6
      obtain ⟨u,ru,hu,mu⟩ := afterPingYes e hg
      have parity : (c.a.q.count != 2) = true := by simp [even] <;> exact even
      simp only [if_neg lo,if_neg even,parity]
      refine ⟨u,((ra.append (rb.append rd)).append rg).append ru,hu,?_⟩
      rw [mu,mg,md,mb,ma]
      exact ⟨_,⟨_,prev,rfl⟩,rfl⟩

theorem pingRoute (e : Boundary c p s) (v : version c.a.q = 0) (k : kind c.a.q = pingKind)
    (h : At c p s t (c.base+824)) (old : Untouched c.a (view p s) (view p t))
    (t4 : t.regs.get? .x14 = some (c.a.connection)) (t5 : t.regs.get? .x15 = some (amount c.a.q))
    (fl : (view p t).read64 (c.frame+112) = flags c.a.q) :
    ∃ u, Runs c p t (pingPath c) u ∧ At c p s u (c.base+1000) ∧
      (result c p s).2 (project c.a (view p u)) := by
  have no : ¬version c.a.q ≠ 0 := fun nz => nz v
  have prev : initial c.a (view p s) (project c.a (view p t)) := funext fun x => (old x.val x.property).symm
  obtain ⟨a,ra,ha,ma,a4,a5,a6⟩ := testSyn e h t4 t5 fl
  by_cases bit : flags c.a.q &&& synBit = 0
  · obtain ⟨u,ru,hu,mu⟩ := noSynYes e ha a6 bit
    simp only [pingPath,if_pos bit,List.append_nil,result,reference,if_neg no,if_pos k,ping,bit,true_or,if_true]
    exact ⟨u,Runs.code (ra.append ru),hu,by rw [mu,ma];exact prev⟩
  obtain ⟨b,rb,hb,mb,b4,b5⟩ := noSynNo e ha a6 bit
  obtain ⟨d,rd,hd,md,d4,d5,d6⟩ := getCount e hb (b4.trans a4) (b5.trans a5)
    (inConnection e 1496 (by decide))
    (by rw [mb,ma];exact (protectData e old (.stateWord (inConnection e 1496 (by decide)))).trans (initialData e).count)
  by_cases full : 4 ≤ c.a.q.count.toNat
  · obtain ⟨u,ru,hu,mu⟩ := fullYes e hd d6 full
    simp only [pingPath,if_neg bit,if_pos full,List.append_nil,result,reference,if_neg no,if_pos k,ping,full,or_true,if_true]
    exact ⟨u,(Runs.code (ra.append rb)).join (Runs.code (rd.append ru)),hu,by rw [mu,md,mb,ma];exact prev⟩
  · obtain ⟨f,rf,hf,mf,f4,f5,f6⟩ := fullNo e hd d6 (show c.a.q.count < 4#64 from Nat.lt_of_not_ge full)
    rw [md,mb,ma] at mf
    rw [← mf] at old
    obtain ⟨u,ru,hu,post⟩ := enqueueRoute e v k bit full hf old (f4.trans d4) (f5.trans d5) (f6.trans d6)
    simp only [pingPath,if_neg bit,if_neg full]
    exact ⟨u,(Runs.code (ra.append rb)).join ((Runs.code (rd.append rf)).join (Runs.code ru)),hu,post⟩

end Libp2p.YamuxFrame.RISCV64
