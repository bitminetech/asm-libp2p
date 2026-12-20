import Proofs.YamuxFrameRISCV64Data
import Proofs.YamuxFrameRISCV64Index
import Proofs.YamuxFrameRISCV64Invoke0
import Proofs.YamuxFrameRISCV64Branch1
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem resolveRoute (e : Boundary c p s) (env : Environment c p s) (ok : found c.a.q)
    (h : At c p s t (c.base+356)) (t0 : t.regs.get? .x10 = some (c.a.state)) (prev : flaggedState c p s (project c.a (view p t)))
    (input : Fields c.a c.frame (view p t)) (slot : (view p t).read64 (c.frame+88) = lookup c.a.q) :
    ∃ u, Runs c p t (resolvePath c) u ∧ At c p s u (c.base+1000) ∧
      (result c p s).2 (project c.a (view p u)) := by
  obtain ⟨a,ra,ha,ma,a0,a1,a2⟩ := indexArgs e h t0
  obtain ⟨b,rb,hb,site,intact,away⟩ := toSlotIndex e ha a0 a1 a2
  rw [ma] at intact away
  have key : (view p b).read64 (c.frame+88) = lookup c.a.q := by erw [shield e away 88 ⟨88,by decide,by decide,by decide,rfl⟩ (by decide),slot]
  obtain ⟨d,rd,hd,md⟩ := invokeIndex e (env.resolve ok) hb site
    (carry prev intact) key
  have same : Untouched c.a (view p t) (view p d) := by
    rw [md]
    exact intact.trans (placeData e _ (⟨96,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+96)) _)
  have buf : (view p d).read64 (c.frame+48) = word (offset c.a.q) := by
    erw [md,savedWord e _ (c.frame+96) (c.frame+48) _ ⟨96,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),shield e away 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide),input.saved]
  have val : (view p d).read64 (c.frame+96) = index c.a.q := by rw [md,savedHere]
  obtain ⟨g,rg,hg,mg,g0,g3,g4⟩ := setIndex e hd buf val
  have fresh : ReadOnly c.a (view p g) := by
    rw [mg]
    exact ReadOnly.set (i:=1464) e.geometry (input.toReadOnly.keep same) (by decide) _
  have indexed : indexedState c p s (project c.a (view p g)) := ⟨_,carry prev same,by rw [mg]⟩
  have slotAt : (view p g).read64 (c.frame+88) = lookup c.a.q := by erw [mg,savedField e _ _ 1464 88 (by decide) ⟨88,by decide,by decide,by decide,rfl⟩,md,savedWord e _ (c.frame+96) (c.frame+88) _ ⟨96,by decide,by decide,by decide,rfl⟩ ⟨88,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),key]
  have offAt : (view p g).read64 (c.frame+48) = word (offset c.a.q) := by erw [mg,savedField e _ _ 1464 48 (by decide) ⟨48,by decide,by decide,by decide,rfl⟩,buf]
  obtain ⟨j,rj,hj,mj,j0,j3,j4,j5,j6,j7⟩ := getSlot e hg g0 g3 g4 slotAt
    (by erw [mg,savedField e _ _ 1464 40 (by decide) ⟨40,by decide,by decide,by decide,rfl⟩,md,savedWord e _ (c.frame+96) (c.frame+40) _ ⟨96,by decide,by decide,by decide,rfl⟩ ⟨40,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),shield e away 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide),input.size])
    (by erw [mg,savedField e _ _ 1464 104 (by decide) ⟨104,by decide,by decide,by decide,rfl⟩,md,savedWord e _ (c.frame+96) (c.frame+104) _ ⟨96,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),shield e away 104 ⟨104,by decide,by decide,by decide,rfl⟩ (by decide),input.kindAt])
  by_cases data : kind c.a.q = 0
  · obtain ⟨k,rk,hk,mk,k0,k3,k4,k5,k6⟩ := windowNo e hj j7 data
    rw [mj] at mk
    rw [← mk] at fresh indexed slotAt offAt
    obtain ⟨u,ru,hu,post⟩ := dataRoute e env ok data hk indexed fresh slotAt offAt
      (k0.trans j0) (k3.trans j3) (k4.trans j4) (k5.trans j5) (k6.trans j6)
    rw [resolvePath,if_pos data]
    refine ⟨u,Runs.join ?_ ru,hu,post⟩
    exact ⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨rfl,rd⟩ (.next ⟨rfl,(rg.append rj).append rk⟩ (.done _)))⟩
  · obtain ⟨k,rk,hk,mk,k0,k3,k4,k5,k6⟩ := windowYes e hj j7 data
    rw [mj] at mk
    rw [← mk] at indexed slotAt offAt
    have src := env.credit ok data _ indexed
    obtain ⟨l,rl,hl,ml,l0,l3,l4⟩ := addCredit e hk ok
      (k0.trans j0) (k3.trans j3) (k4.trans j4) (k5.trans j5) (k6.trans j6) src.fits src.value
    have next : closingState c p s (project c.a (view p l)) := by
      rw [closingState,if_neg data,ml]
      exact ⟨_,indexed,rfl⟩
    have keep (n : Nat) (loc : c.localWord (c.frame+word n)) :
        (view p l).read64 (c.frame+word n) = (view p k).read64 (c.frame+word n) := by
      rw [ml]
      exact (keepStore _ _ (fun x hx hy => e.stackApart x (e.slot _ loc x hy)
        (Args.writesData (Args.edit e.geometry (.send ok) hx)))).whole
    obtain ⟨u,ru,hu,post⟩ := endRoute e env ⟨ok,.inl data⟩ hl next l0 l4 l3
      ((keep 88 ⟨88,by decide,by decide,by decide,rfl⟩).trans slotAt) ((keep 48 ⟨48,by decide,by decide,by decide,rfl⟩).trans offAt)
    rw [resolvePath,if_neg data,resultFound _ _ _ ok.1 ok.2.1]
    rw [closingState,if_neg data] at post
    simp only [selected,if_neg ok.2.2,if_neg data]
    refine ⟨u,Runs.join ?_ ((Runs.code rl).join ru),hu,post⟩
    exact ⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨rfl,rd⟩ (.next ⟨rfl,(rg.append rj).append rk⟩ (.done _)))⟩

theorem selectedRoute (e : Boundary c p s) (env : Environment c p s) (ok : selecting c.a.q) (good : lookup c.a.q ≠ -1)
    (h : At c p s t (c.base+332)) (t5 : t.regs.get? .x15 = some (lookup c.a.q))
    (prev : chosenState c p s (project c.a (view p t)))
    (input : Fields c.a c.frame (view p t)) (slot : (view p t).read64 (c.frame+88) = lookup c.a.q) :
    ∃ u, Runs c p t (selectedPath c) u ∧ At c p s u (c.base+1000) ∧
      (result c p s).2 (project c.a (view p u)) := by
  obtain ⟨a,ra,ha,ma,a0,a4,a5⟩ := setFlags e h t5 input.saved input.flagsAt
  have fr : flaggedState c p s (project c.a (view p a)) := ⟨_,prev,by rw [ma]⟩
  have next : Fields c.a c.frame (view p a) := by
    rw [ma]
    refine ⟨ReadOnly.set (i:=1480) e.geometry input.toReadOnly (by decide) _,?_,?_,?_,?_⟩
    · exact (savedField e _ _ 1480 48 (by decide) ⟨48,by decide,by decide,by decide,rfl⟩).trans input.saved
    · exact (savedField e _ _ 1480 40 (by decide) ⟨40,by decide,by decide,by decide,rfl⟩).trans input.size
    · exact (savedField e _ _ 1480 104 (by decide) ⟨104,by decide,by decide,by decide,rfl⟩).trans input.kindAt
    · exact (savedField e _ _ 1480 112 (by decide) ⟨112,by decide,by decide,by decide,rfl⟩).trans input.flagsAt
  by_cases miss : lookup c.a.q = 0
  · obtain ⟨b,rb,hb,mb,b4⟩ := absentYes e ha a5 miss
    rw [← mb] at fr next
    obtain ⟨u,ru,hu,post⟩ := absentRoute e ok good miss hb (b4.trans a4) fr next.size next.kindAt
    rw [selectedPath,if_pos miss]
    exact ⟨u,(Runs.code (ra.append rb)).join ru,hu,post⟩
  · obtain ⟨b,rb,hb,mb,b0⟩ := absentNo e ha a5 miss
    rw [← mb] at fr next
    obtain ⟨u,ru,hu,post⟩ := resolveRoute e env ⟨ok,good,miss⟩ hb (b0.trans a0) fr next
      (by erw [mb,ma,savedField e _ _ 1480 88 (by decide) ⟨88,by decide,by decide,by decide,rfl⟩,slot])
    rw [selectedPath,if_neg miss]
    exact ⟨u,(Runs.code (ra.append rb)).join ru,hu,post⟩

end Libp2p.YamuxFrame.RISCV64
