import Proofs.MplexFrameX86_64Ends
import Proofs.MplexFrameX86_64Create
import Proofs.MplexFrameX86_64Invoke0
import Proofs.MplexFrameX86_64Branch1

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem createRoute (e : Boundary rights c s) (env : Environment rights c s) (ok : malformed c.a.q = false)
    (newStream : flag c.a.q = 0) (miss : lookup c.a.q = 0)
    (h : At c s t (c.base+220)) (prev : preparedState c.a (view s.mem) (project c.a (view t.mem)))
    (data : QueryData c.a c.frame (view t.mem)) :
    ∃ u, Runs rights c t (createPath c) u ∧ At c s u (c.base+967) ∧
      (result c s).2 (project c.a (view u.mem)) := by
  obtain ⟨valid,extent,conn,id,flags⟩ := e.geometry.create ok newStream miss
  obtain ⟨a,ra,ha,ma,a0,a1,a2⟩ := createArgs e h data.saved
  obtain ⟨b,rb,hb,site,intact,away⟩ := toCreate e ha a0 a1 a2
  have same : Untouched c.a (view t.mem) (view b.mem) := by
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

theorem newRoute (e : Boundary rights c s) (env : Environment rights c s) (ok : malformed c.a.q = false)
    (newStream : flag c.a.q = 0) (h : At c s t (c.base+210))
    (t4 : t.regs.r8 = lookup c.a.q)
    (prev : preparedState c.a (view s.mem) (project c.a (view t.mem)))
    (data : QueryData c.a c.frame (view t.mem)) :
    ∃ u, Runs rights c t (newPath c) u ∧ At c s u (c.base+967) ∧
      (result c s).2 (project c.a (view u.mem)) := by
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

end Libp2p.MplexFrame.X86_64
