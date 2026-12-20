import Proofs.YamuxFrameARM64Search
import Proofs.YamuxFrameARM64Ping
import Proofs.YamuxFrameARM64Header
import Proofs.YamuxFrameARM64Restore

namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem headerRoute (e : Boundary c s) (env : Environment c s) (v : version c.a.q = 0)
    (h : At c s t (c.base+56)) (old : Untouched c.a s.mem t.mem)
    (off : t.mem.read64 (c.frame+48) = word (offset c.a.q)) (t0 : t.readReg64 .x0 = c.a.state) (t4 : t.readReg64 .x4 = c.a.connection)
    (t7 : t.readReg64 .x7 = c.a.q.first) :
    ∃ u, Runs c t (headerPath c) u ∧ At c s u (c.base+1040) ∧
      (result c s).2 (project c.a u.mem) := by
  obtain ⟨a,ra,ha,ma,a0,a4,a7⟩ := typeFlags e h t0 t4 t7
  obtain ⟨b,rb,hb,mb,b0,b4⟩ := streamID e ha a0 a4 a7
  have before : Untouched c.a s.mem b.mem := by
    rw [mb,ma]
    exact ((old.trans (placeData e _ (⟨104,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+104)) _)).trans (placeData e _ (⟨112,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+112)) _)).trans (placeData e _ (⟨72,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+72)) _)
  obtain ⟨d,rd,hd,md,d0,d4,d5,d6⟩ := sizeBytes e hb b0 b4 (inConnection e 1440 (by decide))
    ((protectData e before (.stateWord (inConnection e 1440 (by decide)))).trans (initialData e).second)
    (by erw [mb,ma,savedWord e _ (c.frame+72) (c.frame+104) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+112) (c.frame+104) _ ⟨112,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedHere];rfl)
  have same : Untouched c.a s.mem d.mem := by rw [md];exact before.trans (placeData e _ (⟨40,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+40)) _)
  have fields : Fields c.a c.frame d.mem := by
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

theorem verified (entry : Entry c s) :
    ∃ tr u, Execution c s tr u ∧ Good c s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,ha,old,a0,a1,_,_⟩ := enter e
  obtain ⟨b,rb,hb,mb,b0,b4,b5,b7⟩ := versionByte e ha a0 a1
    ((protectData e old .selected).trans (initialData e).selected) (inConnection e 1432 (by decide))
    ((protectData e old (.stateWord (inConnection e 1432 (by decide)))).trans (initialData e).first)
  have same : Untouched c.a s.mem b.mem := by rw [mb];exact old.trans (placeData e _ (⟨48,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+48)) _)
  have body : ∃ t, Runs c s (bodyPath c) t ∧ At c s t (c.base+1040) ∧
      (result c s).2 (project c.a t.mem) := by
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

end Libp2p.YamuxFrame.ARM64
