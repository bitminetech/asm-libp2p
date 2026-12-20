import Proofs.MplexFrameRISCV64Ends
import Proofs.MplexFrameRISCV64Create
import Proofs.MplexFrameRISCV64Invoke0
import Proofs.MplexFrameRISCV64Branch1
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem createRoute (e : Boundary c p s) (env : Environment c p s) (ok : malformed c.a.q = false)
    (newStream : flag c.a.q = 0) (miss : lookup c.a.q = 0)
    (h : At c p s t (c.base+168)) (prev : preparedState c.a (view p s) (project c.a (view p t)))
    (data : QueryData c.a c.frame (view p t)) :
    ∃ u, Runs c p t (createPath c) u ∧ At c p s u (c.base+736) ∧
      (result c p s).2 (project c.a (view p u)) := by
  obtain ⟨valid,extent,conn,id,flags⟩ := e.geometry.create ok newStream miss
  obtain ⟨a,ra,ha,ma,a0,a1,a2⟩ := createArgs e h data.saved
  obtain ⟨b,rb,hb,site,intact,away⟩ := toCreate e ha a0 a1 a2
  have same : Untouched c.a (view p t) (view p b) := by
    apply Untouched.trans _ intact
    rw [ma]
    exact placeData e _ (⟨64,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+64)) _
  have sideZero : side c.a.q = 0 := by rw [side,newStream];rfl
  obtain ⟨g,rg,hg,post,rd,off,slot⟩ := invokeCreate e (env.create ok newStream miss)
    valid extent hb site (carry prev same) (data.toReadOnly.keep same)
    (by erw [shield e away 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),data.saved])
    (by erw [shield e away 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedHere,conn])
    (by erw [shield e away 72 ⟨72,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedWord e _ (c.frame+64) (c.frame+72) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),data.id,id])
    (by erw [shield e away 80 ⟨80,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedWord e _ (c.frame+64) (c.frame+80) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨80,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),data.side,sideZero,flags])
  obtain ⟨d,rd',hd,md,d4⟩ := getSlot e hg slot
  have clean : ¬malformed c.a.q = true := by rw [ok];decide
  have no : ¬lookup c.a.q ≠ 0 := fun bad => bad miss
  by_cases full : StreamNew.slot c.a.q.stream = 0
  · obtain ⟨j,rj,hj,mj⟩ := createdNo e hd d4 full
    rw [md] at mj
    rw [← mj] at post rd off
    obtain ⟨u,ru,hu,done⟩ := resetRoute e (env.reset ok newStream miss full) hj post rd off
    simp only [createPath,if_pos full,result,reference,if_neg clean,if_pos newStream,if_neg no]
    refine ⟨u,Runs.join ?_ ru,hu,done⟩
    exact ⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨rfl,rg⟩ (.next ⟨rfl,rd'.append rj⟩ (.done _)))⟩
  · obtain ⟨u,ru,hu,mu⟩ := createdYes e hd d4 full
    rw [md] at mu
    rw [← mu] at post
    simp only [createPath,if_neg full,List.append_nil,result,reference,if_neg clean,if_pos newStream,if_neg no]
    exact ⟨u,⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨rfl,rg⟩ (.next ⟨rfl,rd'.append ru⟩ (.done _)))⟩,hu,post⟩

theorem newRoute (e : Boundary c p s) (env : Environment c p s) (ok : malformed c.a.q = false)
    (newStream : flag c.a.q = 0) (h : At c p s t (c.base+164))
    (t4 : t.regs.get? .x14 = some (lookup c.a.q))
    (prev : preparedState c.a (view p s) (project c.a (view p t)))
    (data : QueryData c.a c.frame (view p t)) :
    ∃ u, Runs c p t (newPath c) u ∧ At c p s u (c.base+736) ∧
      (result c p s).2 (project c.a (view p u)) := by
  by_cases miss : lookup c.a.q = 0
  · obtain ⟨a,ra,ha,ma⟩ := duplicateNo e h t4 miss
    rw [← ma] at prev data
    obtain ⟨u,ru,hu,post⟩ := createRoute e env ok newStream miss ha prev data
    rw [newPath,if_pos miss]
    exact ⟨u,Runs.join (Runs.code ra) ru,hu,post⟩
  · obtain ⟨a,ra,ha,ma⟩ := duplicateYes e h t4 miss
    rw [← ma] at prev data
    obtain ⟨u,ru,hu,post⟩ := failRoute e (env.duplicate ok newStream miss) ha prev data.selected
    have clean : ¬malformed c.a.q = true := by rw [ok];decide
    simp only [newPath,if_neg miss,result,reference,if_neg clean,if_pos newStream,if_pos miss]
    exact ⟨u,Runs.join (Runs.code ra) ru,hu,post⟩

end Libp2p.MplexFrame.RISCV64
