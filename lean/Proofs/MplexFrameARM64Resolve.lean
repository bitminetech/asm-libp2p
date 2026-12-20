import Proofs.MplexFrameARM64Signals
import Proofs.MplexFrameARM64Index
import Proofs.MplexFrameARM64Invoke1
import Proofs.MplexFrameARM64Branch1
import Proofs.MplexFrameARM64Branch2

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem resolveRoute (e : Boundary c s) (env : Environment c s) (ok : malformed c.a.q = false)
    (existingStream : flag c.a.q ≠ 0) (found : lookup c.a.q ≠ 0)
    (h : At c s t (c.base+280)) (prev : preparedState c.a s.mem (project c.a t.mem))
    (input : ReadOnly c.a t.mem) (off : t.mem.read64 (c.frame+48) = word (offset c.a.q)) (slot : t.mem.read64 (c.frame+88) = lookup c.a.q) :
    ∃ u, Runs c t (resolvePath c) u ∧ At c s u (c.base+768) ∧
      (result c s).2 (project c.a u.mem) := by
  obtain ⟨a,ra,ha,ma,a0,a1,a2⟩ := indexArgs e h
  obtain ⟨b,rb,hb,site,intact,away⟩ := toSlotIndex e ha a0 a1 a2
  rw [ma] at intact away
  have key : b.mem.read64 (c.frame+88) = lookup c.a.q := by erw [shield e away 88 ⟨88,by decide,by decide,by decide,rfl⟩ (by decide),slot]
  obtain ⟨d,rd,hd,md⟩ := invokeIndex e (env.resolve ok existingStream found) hb site
    (carry prev intact) key
  have same : Untouched c.a t.mem d.mem := by
    rw [md]
    exact intact.trans (placeData e _ (⟨96,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+96)) _)
  have buf : d.mem.read64 (c.frame+48) = word (offset c.a.q) := by
    erw [md,savedWord e _ (c.frame+96) (c.frame+48) _ ⟨96,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),shield e away 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide),off]
  have val : d.mem.read64 (c.frame+96) = index c.a.q := by rw [md,savedHere]
  obtain ⟨g,rg,hg,mg,g0,g3,g4⟩ := setIndex e hd buf val
  have fresh : ReadOnly c.a g.mem := by
    rw [mg]
    exact ReadOnly.set (i:=1464) e.geometry (input.keep same) (by decide) _
  have indexed : indexedState c s (project c.a g.mem) := ⟨_,carry prev same,by rw [mg]⟩
  obtain ⟨j,rj,hj,mj,j0,j1,j3,j4,j5⟩ := dataFlag e hg g0 g3 g4 fresh.header
  change j.readReg64 .x5 = flag c.a.q at j5
  by_cases low : (flag c.a.q).toNat < 3
  · obtain ⟨k,rk,hk,mk,k1,k4⟩ := signaledNo e hj j5 low
    rw [mj] at mk
    rw [← mk] at fresh indexed
    obtain ⟨u,ru,hu,post⟩ := payloadRoute e ok existingStream found low hk indexed fresh
      (k1.trans j1) (k4.trans j4)
    rw [resolvePath,if_pos low]
    refine ⟨u,Runs.join ?_ (Runs.code ru),hu,post⟩
    exact ⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨rfl,rd⟩ (.next ⟨rfl,(rg.append rj).append rk⟩ (.done _)))⟩
  · obtain ⟨k,rk,hk,mk,k0,k1,k3,k4,k5⟩ := signaledYes e hj j5 (Nat.le_of_not_lt low)
    rw [mj] at mk
    rw [← mk] at fresh indexed
    obtain ⟨u,ru,hu,post⟩ := signalRoute e env ok existingStream found low hk indexed fresh
      (by erw [mk,mg,savedField e _ _ 1464 48 (by decide) ⟨48,by decide,by decide,by decide,rfl⟩,buf])
      (by erw [mk,mg,savedField e _ _ 1464 88 (by decide) ⟨88,by decide,by decide,by decide,rfl⟩,md,savedWord e _ (c.frame+96) (c.frame+88) _ ⟨96,by decide,by decide,by decide,rfl⟩ ⟨88,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),key])
      (k0.trans j0) (k1.trans j1) (k4.trans j4) (k3.trans j3) (k5.trans j5)
    rw [resolvePath,if_neg low]
    refine ⟨u,Runs.join ?_ ru,hu,post⟩
    exact ⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨rfl,rd⟩ (.next ⟨rfl,(rg.append rj).append rk⟩ (.done _)))⟩

theorem existingRoute (e : Boundary c s) (env : Environment c s) (ok : malformed c.a.q = false)
    (existingStream : flag c.a.q ≠ 0)
    (h : At c s t (c.base+272)) (t4 : t.readReg64 .x4 = lookup c.a.q)
    (prev : preparedState c.a s.mem (project c.a t.mem))
    (input : ReadOnly c.a t.mem) (off : t.mem.read64 (c.frame+48) = word (offset c.a.q)) (slot : t.mem.read64 (c.frame+88) = lookup c.a.q) :
    ∃ u, Runs c t (existingPath c) u ∧ At c s u (c.base+768) ∧
      (result c s).2 (project c.a u.mem) := by
  by_cases miss : lookup c.a.q = 0
  · obtain ⟨u,ru,hu,mu⟩ := missingYes e h t4 miss
    have clean : ¬malformed c.a.q = true := by rw [ok];decide
    rw [← mu] at prev
    simp only [existingPath,if_pos miss,List.append_nil,result,reference,if_neg clean,if_neg existingStream]
    exact ⟨u,Runs.code ru,hu,prev⟩
  · obtain ⟨a,ra,ha,ma⟩ := missingNo e h t4 miss
    rw [← ma] at prev input off slot
    obtain ⟨u,ru,hu,post⟩ := resolveRoute e env ok existingStream miss ha prev input off slot
    rw [existingPath,if_neg miss]
    exact ⟨u,Runs.join (Runs.code ra) ru,hu,post⟩

end Libp2p.MplexFrame.ARM64
