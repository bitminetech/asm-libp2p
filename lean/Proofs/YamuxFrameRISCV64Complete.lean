import Proofs.YamuxFrameRISCV64Search
import Proofs.YamuxFrameRISCV64Ping
import Proofs.YamuxFrameRISCV64Header
import Proofs.YamuxFrameRISCV64Restore
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem headerRoute (e : Boundary c p s) (env : Environment c p s) (v : version c.a.q = 0)
    (h : At c p s t (c.base+52)) (old : Untouched c.a (view p s) (view p t))
    (off : (view p t).read64 (c.frame+48) = word (offset c.a.q)) (t0 : t.regs.get? .x10 = some (c.a.state)) (t4 : t.regs.get? .x14 = some (c.a.connection))
    (t7 : t.regs.get? .x17 = some (c.a.q.first)) :
    ∃ u, Runs c p t (headerPath c) u ∧ At c p s u (c.base+1000) ∧
      (result c p s).2 (project c.a (view p u)) := by
  obtain ⟨a,ra,ha,ma,a0,a4,a7⟩ := typeFlags e h t0 t4 t7
  obtain ⟨b,rb,hb,mb,b0,b4⟩ := streamID e ha a0 a4 a7
  have before : Untouched c.a (view p s) (view p b) := by
    rw [mb,ma]
    exact ((old.trans (placeData e _ (⟨104,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+104)) _)).trans (placeData e _ (⟨112,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+112)) _)).trans (placeData e _ (⟨72,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+72)) _)
  obtain ⟨d,rd,hd,md,d0,d4,d5,d6⟩ := sizeBytes e hb b0 b4 (inConnection e 1440 (by decide))
    ((protectData e before (.stateWord (inConnection e 1440 (by decide)))).trans (initialData e).second)
    (by erw [mb,ma,savedWord e _ (c.frame+72) (c.frame+104) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+112) (c.frame+104) _ ⟨112,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedHere];rfl)
  have same : Untouched c.a (view p s) (view p d) := by rw [md];exact before.trans (placeData e _ (⟨40,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+40)) _)
  have fields : Fields c.a c.frame (view p d) := by
    refine ⟨⟨(protectData e same .selected).trans (initialData e).selected⟩,?_,?_,?_,?_⟩
    · erw [md,mb,ma,savedWord e _ (c.frame+40) (c.frame+48) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+72) (c.frame+48) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+112) (c.frame+48) _ ⟨112,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+104) (c.frame+48) _ ⟨104,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),off]
    · rw [md,savedHere];rfl
    · erw [md,mb,ma,savedWord e _ (c.frame+40) (c.frame+104) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+72) (c.frame+104) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+112) (c.frame+104) _ ⟨112,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedHere];rfl
    · erw [md,mb,ma,savedWord e _ (c.frame+40) (c.frame+112) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨112,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+72) (c.frame+112) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨112,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedHere];rfl
  by_cases isPing : kind c.a.q = pingKind
  · obtain ⟨f,rf,hf,mf,f4,f5⟩ := isPingYes e hd d6 isPing
    rw [← mf] at fields same
    obtain ⟨u,ru,hu,post⟩ := pingRoute e v isPing hf same (f4.trans d4) (f5.trans d5) fields.flagsAt
    rw [headerPath,if_pos isPing]
    exact ⟨u,(Runs.code (((ra.append rb).append rd).append rf)).join ru,hu,post⟩
  · obtain ⟨f,rf,hf,mf,f0,f6⟩ := isPingNo e hd d6 isPing
    rw [← mf] at fields same
    obtain ⟨u,ru,hu,post⟩ := checkRoute e env v isPing hf (f0.trans d0) (f6.trans d6) same fields
      (by erw [mf,md,mb,savedWord e _ (c.frame+40) (c.frame+72) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedHere];rfl)
    rw [headerPath,if_neg isPing]
    exact ⟨u,(Runs.code (((ra.append rb).append rd).append rf)).join ru,hu,post⟩

theorem verified (entry : Entry c p s) :
    ∃ tr u, Execution c p s tr u ∧ Good c p s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,ha,old,a0,a1,_,_⟩ := enter e
  obtain ⟨b,rb,hb,mb,b0,b4,b5,b7⟩ := versionByte e ha a0 a1
    ((protectData e old .selected).trans (initialData e).selected) (inConnection e 1432 (by decide))
    ((protectData e old (.stateWord (inConnection e 1432 (by decide)))).trans (initialData e).first)
  have same : Untouched c.a (view p s) (view p b) := by rw [mb];exact old.trans (placeData e _ (⟨48,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+48)) _)
  have body : ∃ t, Runs c p s (bodyPath c) t ∧ At c p s t (c.base+1000) ∧
      (result c p s).2 (project c.a (view p t)) := by
    by_cases v : version c.a.q ≠ 0
    · obtain ⟨d,rd,hd,md⟩ := badVersionYes e hb b5 v
      rw [← md] at same
      obtain ⟨u,ru,hu,post⟩ := failRoute e (env.malformedInput (.inl v)) hd
        (funext fun x => (same _ x.property).symm)
        ((protectData e same .selected).trans (initialData e).selected)
      simp only [bodyPath,result,reference,if_pos v]
      exact ⟨u,(Runs.code ((ra.append rb).append rd)).join ru,hu,post⟩
    · have good := Classical.byContradiction v
      obtain ⟨d,rd,hd,md,d0,d4,d7⟩ := badVersionNo e hb b5 good
      rw [← md] at same
      obtain ⟨u,ru,hu,post⟩ := headerRoute e env good hd same
        (by rw [md,mb,savedHere]) (d0.trans b0) (d4.trans b4) (d7.trans b7)
      rw [bodyPath,if_neg v]
      exact ⟨u,(Runs.code ((ra.append rb).append rd)).join ru,hu,post⟩
  obtain ⟨t,rt,ht,post⟩ := body
  obtain ⟨u,ru,abi,status,frame,mu⟩ := finish e ht
  obtain ⟨tr,path⟩ := rt.join (Runs.code ru)
  rw [← mu] at post
  exact ⟨tr,u,path,⟨status,post⟩,abi,frame⟩

end Libp2p.YamuxFrame.RISCV64
