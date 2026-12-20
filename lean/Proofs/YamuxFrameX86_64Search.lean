import Proofs.YamuxFrameX86_64Resolve
import Proofs.YamuxFrameX86_64Choose
import Proofs.YamuxFrameX86_64Parse
import Proofs.YamuxFrameX86_64Branch0

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem searchRoute (e : Boundary rights c s) (env : Environment rights c s) (ok : selecting c.a.q)
    (h : At c s t (c.base+324)) (t0 : t.regs.rdi = c.a.state)
    (old : Untouched c.a (view s.mem) (view t.mem)) (fields : Fields c.a c.frame (view t.mem))
    (id : (view t.mem).read64 (c.frame+72) = wire c.a.q) :
    ∃ u, Runs rights c t (searchPath c) u ∧ At c s u (c.base+1254) ∧
      (result c s).2 (project c.a (view u.mem)) := by
  obtain ⟨a,ra,ha,ma,a0,a1,a2⟩ := chooseArgs e h t0 fields.saved fields.flagsAt
  obtain ⟨b,rb,hb,site,intact,away⟩ := toChoose e ha a0 a1 a2
  have same : Untouched c.a (view t.mem) (view b.mem) := by
    refine Untouched.trans ?_ intact
    rw [ma]
    exact (placeData e _ (⟨64,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+64)) _).trans
      (placeData e _ (⟨80,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+80)) _)
  have next : Fields c.a c.frame (view b.mem) := by
    refine ⟨fields.toReadOnly.keep same,?_,?_,?_,?_⟩
    · erw [shield e away 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedWord e _ (c.frame+80) (c.frame+48) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),fields.saved]
    · erw [shield e away 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedWord e _ (c.frame+80) (c.frame+40) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨40,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+64) (c.frame+40) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨40,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),fields.size]
    · erw [shield e away 104 ⟨104,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedWord e _ (c.frame+80) (c.frame+104) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+64) (c.frame+104) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),fields.kindAt]
    · erw [shield e away 112 ⟨112,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedWord e _ (c.frame+80) (c.frame+112) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨112,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+64) (c.frame+112) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨112,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),fields.flagsAt]
  obtain ⟨valid,extent,conn,w,sideEq⟩ := e.geometry.search ok
  obtain ⟨d,rd,hd,prev,input,slot⟩ := invokeChoose e (env.search ok) valid extent hb site
    (funext fun x => ((old.trans same) x.val x.property).symm) next
    (by erw [shield e away 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedWord e _ (c.frame+80) (c.frame+64) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedHere,conn])
    (by erw [shield e away 72 ⟨72,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedWord e _ (c.frame+80) (c.frame+72) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),savedWord e _ (c.frame+64) (c.frame+72) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),id,w])
    (by erw [shield e away 80 ⟨80,by decide,by decide,by decide,rfl⟩ (by decide),ma,savedHere,sideEq];rfl)
  obtain ⟨g,rg,hg,mg,g5⟩ := getMatch e hd slot
  by_cases bad : lookup c.a.q = -1
  · obtain ⟨j,rj,hj,mj⟩ := rejectedYes e hg g5 bad
    rw [mg] at mj
    rw [← mj] at prev input
    obtain ⟨u,ru,hu,post⟩ := failRoute e (env.rejected ok bad) hj prev input.selected
    have ne := BitVec.ne_of_lt ok.2.1
    have no : ¬(pingKind ≤ kind c.a.q ∨ wire c.a.q = 0) :=
      not_or.mpr ⟨BitVec.not_le.mpr ok.2.1,ok.2.2⟩
    have v : ¬version c.a.q ≠ 0 := fun notZero => notZero ok.1
    simp only [searchPath,result,reference,if_neg v,if_neg ne,if_neg no,if_pos bad]
    refine ⟨u,Runs.join ?_ ru,hu,post⟩
    exact ⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨rfl,rd⟩ (.next ⟨rfl,rg.append rj⟩ (.done _)))⟩
  · obtain ⟨j,rj,hj,mj,j5⟩ := rejectedNo e hg g5 bad
    rw [mg] at mj
    rw [← mj] at prev input slot
    obtain ⟨u,ru,hu,post⟩ := selectedRoute e env ok bad hj (j5.trans g5) prev input slot
    rw [searchPath,if_neg bad]
    refine ⟨u,Runs.join ?_ ru,hu,post⟩
    exact ⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨rfl,rd⟩ (.next ⟨rfl,rg.append rj⟩ (.done _)))⟩

theorem checkRoute (e : Boundary rights c s) (env : Environment rights c s) (v : version c.a.q = 0)
    (ne : kind c.a.q ≠ pingKind)
    (h : At c s t (c.base+299)) (t0 : t.regs.rdi = c.a.state) (t6 : t.regs.r10 = kind c.a.q)
    (old : Untouched c.a (view s.mem) (view t.mem)) (fields : Fields c.a c.frame (view t.mem))
    (id : (view t.mem).read64 (c.frame+72) = wire c.a.q) :
    ∃ u, Runs rights c t (checkPath c) u ∧ At c s u (c.base+1254) ∧
      (result c s).2 (project c.a (view u.mem)) := by
  have no : ¬version c.a.q ≠ 0 := fun notZero => notZero v
  by_cases bad : pingKind ≤ kind c.a.q
  · obtain ⟨a,ra,ha,ma⟩ := badTypeYes e h t6 bad
    rw [← ma] at old fields
    obtain ⟨u,ru,hu,post⟩ := failRoute e (env.malformedInput (.inr ⟨ne,.inl bad⟩)) ha
      (funext fun x => (old _ x.property).symm) fields.selected
    simp only [checkPath,if_pos bad,result,reference,if_neg no,if_neg ne,if_pos (Or.inl bad : pingKind ≤ kind c.a.q ∨ wire c.a.q = 0)]
    exact ⟨u,(Runs.code ra).join ru,hu,post⟩
  obtain ⟨a,ra,ha,ma,a0⟩ := badTypeNo e h t6 (BitVec.not_le.mp bad)
  obtain ⟨b,rb,hb,mb,b0,b5⟩ := fetchID e ha (a0.trans t0) (by rw [ma,id])
  by_cases zero : wire c.a.q = 0
  · obtain ⟨d,rd,hd,md⟩ := zeroIDYes e hb b5 zero
    rw [mb,ma] at md
    rw [← md] at fields old
    obtain ⟨u,ru,hu,post⟩ := failRoute e (env.malformedInput (.inr ⟨ne,.inr zero⟩)) hd
      (funext fun x => (old _ x.property).symm) fields.selected
    simp only [checkPath,if_neg bad,if_pos zero,result,reference,if_neg no,if_neg ne,if_pos (Or.inr zero : pingKind ≤ kind c.a.q ∨ wire c.a.q = 0)]
    exact ⟨u,(Runs.code ra).join ((Runs.code (rb.append rd)).join ru),hu,post⟩
  · obtain ⟨d,rd,hd,md,d0⟩ := zeroIDNo e hb b5 zero
    rw [mb,ma] at md
    rw [← md] at fields old id
    obtain ⟨u,ru,hu,post⟩ := searchRoute e env ⟨v,BitVec.not_le.mp bad,zero⟩ hd (d0.trans b0) old fields id
    simp only [checkPath,if_neg bad,if_neg zero]
    exact ⟨u,(Runs.code ra).join ((Runs.code (rb.append rd)).join ru),hu,post⟩

end Libp2p.YamuxFrame.X86_64
