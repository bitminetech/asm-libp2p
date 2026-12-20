import Models.MplexFrameX86_64Route
import Proofs.MplexFrameX86_64Validate
import Proofs.MplexFrameX86_64Invoke0
import Proofs.MplexFramePreserve

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem setup (e : Boundary rights c s) (ok : malformed c.a.q = false)
    (h : At c s t (c.base+99)) (args : Accepted c t)
    (old : Untouched c.a (view s.mem) (view t.mem))
    (saved : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment rights c.base t (setupEvents c) u ∧ Held c s u ∧ FindSite c u ∧
      preparedState c.a (view s.mem) (project c.a (view u.mem)) ∧ QueryData c.a c.frame (view u.mem) := by
  obtain ⟨t0,t1,t4,t5,t6⟩ := args
  obtain ⟨a,ra,ha,ma,a0,a1,a4,a6⟩ := initFrame e h t0 t1 t4 t5 t6
  have data := initialData e
  have input : ReadOnly c.a (view s.mem) := ⟨data.selected,data.header,data.length⟩
  have rd : ReadOnly c.a (view a.mem) := by
    rw [ma]
    exact ReadOnly.set (i:=1480) e.geometry (ReadOnly.set (i:=1464) e.geometry
      (ReadOnly.set (i:=1472) e.geometry (input.keep old) (by decide) _) (by decide) _) (by decide) _
  have head : (view a.mem).read64 (c.a.connection+1520) = MuxFind.headIndex c.a.q.chain := by
    erw [ma,keepHead _ _ 1480 (by decide),keepHead _ _ 1464 (by decide),keepHead _ _ 1472 (by decide)]
    exact (protectData e old (.stateWord e.geometry.headFits)).trans (data.head ok)
  have savedA : (view a.mem).read64 (c.frame+48) = word (offset c.a.q) := by
    rw [ma]
    have keep (m : Arm64.Memory) (v : Word) (k : Nat) (fit : k = 1464 ∨ k = 1472 ∨ k = 1480) :
        (m.write64 (c.a.connection+word k) v).read64 (c.frame+48) = m.read64 (c.frame+48) :=
      (keepStore _ _ (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hy)
          (Args.writesData (Args.edit e.geometry (.field fit) hx)))).whole
    erw [keep _ _ 1480 (by decide),keep _ _ 1464 (by decide),keep _ _ 1472 (by decide),saved]
  obtain ⟨b,rb,hb,mb,b0,b1,b2⟩ := findArgs e ha a0 a1 a4 a6 e.geometry.headFits head rd.header
  obtain ⟨u,ru,hu,site,intact,away⟩ := toFind e hb b0 b1 b2
  have same : Untouched c.a (view a.mem) (view u.mem) := by
    apply Untouched.trans _ intact
    rw [mb]
    exact ((placeData e _ (⟨64,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+64)) _).trans
      (placeData e _ (⟨72,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+72)) _)).trans
      (placeData e _ (⟨80,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+80)) _)
  refine ⟨u,(ra.append rb).append ru,hu,site,carry (m:=(view a.mem)) ?_ same,rd.keep same,?_,?_,?_,?_⟩
  · rw [ma]
    exact ⟨_,⟨_,⟨_,funext fun x => (old _ x.property).symm,rfl⟩,rfl⟩,rfl⟩
  · erw [shield e away 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide),mb,
        savedWord e _ (c.frame+80) (c.frame+48) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
        savedWord e _ (c.frame+72) (c.frame+48) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
        savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
        savedA]
  · erw [shield e away 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide),mb,
        savedWord e _ (c.frame+80) (c.frame+64) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
        savedWord e _ (c.frame+72) (c.frame+64) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
        savedHere]
  · erw [shield e away 72 ⟨72,by decide,by decide,by decide,rfl⟩ (by decide),mb,
        savedWord e _ (c.frame+80) (c.frame+72) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
        savedHere]
    all_goals rfl
  · erw [shield e away 80 ⟨80,by decide,by decide,by decide,rfl⟩ (by decide),mb,
        savedHere]
    all_goals rfl

end Libp2p.MplexFrame.X86_64
