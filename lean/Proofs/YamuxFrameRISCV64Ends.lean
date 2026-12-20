import Proofs.YamuxFrameRISCV64Paths
import Proofs.YamuxFrameRISCV64Form
import Proofs.YamuxFrameRISCV64Fail
import Proofs.YamuxFrameRISCV64Finish
import Proofs.YamuxFrameRISCV64Branch4
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem failRoute (e : Boundary c p s) {before : States c.a} (env : FailEnvironment c p s before)
    (h : At c p s t (c.base+980)) (prev : before (project c.a (view p t)))
    (sel : (view p t).read64 c.a.input = word (offset c.a.q)) :
    ∃ u, Runs c p t (failurePath c) u ∧ At c p s u (c.base+1000) ∧
      failState c p c.a.q.error before (project c.a (view p u)) := by
  obtain ⟨a,ra,ha,ma,a0,a1,a2,a3⟩ := failureArgs e h
  obtain ⟨b,rb,hb,site,intact,_⟩ := toFail e ha a0 a1 a2 a3
  rw [ma] at intact
  obtain ⟨tr,u,ru,hu,_,post⟩ := invokeFail e env hb site (carry prev intact)
    ((protectData e intact .selected).trans sel)
  exact ⟨u,⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨tr,rfl,ru⟩ (.done _))⟩,hu,post⟩

theorem endRoute (e : Boundary c p s) (env : Environment c p s) (cl : closing c.a.q)
    (h : At c p s t (c.base+444)) (prev : closingState c p s (project c.a (view p t)))
    (t0 : t.regs.get? .x10 = some (c.a.state))
    (t4 : t.regs.get? .x14 = some (c.a.connection))
    (t3 : t.regs.get? .x13 = some (index c.a.q))
    (slot : (view p t).read64 (c.frame+88) = lookup c.a.q)
    (saved : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Runs c p t (finishPath c) u ∧ At c p s u (c.base+1000) ∧
      finishState c p c.a.q.finish (closingState c p s) (project c.a (view p u)) := by
  obtain ⟨a,ra,ha,a0,same,fields⟩ := form e cl (env.source cl _ prev) h t0 t4 t3 slot saved
  obtain ⟨b,rb,hb,mb,b0,b1,b2⟩ := finishArgs e ha a0
  obtain ⟨g,rg,hg,site,intact,away⟩ := toFinishFrame e hb b0 b1 b2
  rw [mb] at intact away
  obtain ⟨d,rd,hd,post⟩ := invokeFinish e (env.finish cl) hg site (carry prev (same.trans intact))
    (fields _ (fun j lo hi al => shield e away j ⟨j,by omega,hi,al,rfl⟩ (by omega)))
  obtain ⟨u,ru,hu,mu⟩ := afterFinishYes e hd
  rw [← mu] at post
  exact ⟨u,⟨_,.next ⟨rfl,(ra.append rb).append rg⟩ (.next ⟨rfl,rd⟩ (.next ⟨rfl,ru⟩ (.done _)))⟩,hu,post⟩

end Libp2p.YamuxFrame.RISCV64
