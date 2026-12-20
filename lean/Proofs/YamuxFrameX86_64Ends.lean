import Proofs.YamuxFrameX86_64Paths
import Proofs.YamuxFrameX86_64Form
import Proofs.YamuxFrameX86_64Fail
import Proofs.YamuxFrameX86_64Finish
import Proofs.YamuxFrameX86_64Branch4

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem failRoute (e : Boundary rights c s) {before : States c.a} (env : FailEnvironment rights c s before)
    (h : At c s t (c.base+1229)) (prev : before (project c.a (view t.mem)))
    (sel : (view t.mem).read64 c.a.input = word (offset c.a.q)) :
    ∃ u, Runs rights c t (failurePath c) u ∧ At c s u (c.base+1254) ∧
      failState c c.a.q.error before (project c.a (view u.mem)) := by
  obtain ⟨a,ra,ha,ma,a0,a1,a2,a3⟩ := failureArgs e h
  obtain ⟨b,rb,hb,site,intact,_⟩ := toFail e ha a0 a1 a2 a3
  rw [ma] at intact
  obtain ⟨tr,u,ru,hu,_,post⟩ := invokeFail e env hb site (carry prev intact)
    ((protectData e intact .selected).trans sel)
  exact ⟨u,⟨_,.next ⟨rfl,ra.append rb⟩ (.next ⟨tr,rfl,ru⟩ (.done _))⟩,hu,post⟩

theorem endRoute (e : Boundary rights c s) (env : Environment rights c s) (cl : closing c.a.q)
    (h : At c s t (c.base+531)) (prev : closingState c s (project c.a (view t.mem)))
    (t0 : t.regs.rdi = c.a.state)
    (t4 : t.regs.r8 = c.a.connection)
    (t3 : t.regs.rcx = index c.a.q)
    (slot : (view t.mem).read64 (c.frame+88) = lookup c.a.q)
    (saved : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Runs rights c t (finishPath c) u ∧ At c s u (c.base+1254) ∧
      finishState c c.a.q.finish (closingState c s) (project c.a (view u.mem)) := by
  obtain ⟨a,ra,ha,a0,same,fields⟩ := form e cl (env.source cl _ prev) h t0 t4 t3 slot saved
  obtain ⟨b,rb,hb,mb,b0,b1,b2⟩ := finishArgs e ha a0
  obtain ⟨g,rg,hg,site,intact,away⟩ := toFinishFrame e hb b0 b1 b2
  rw [mb] at intact away
  obtain ⟨d,rd,hd,post⟩ := invokeFinish e (env.finish cl) hg site (carry prev (same.trans intact))
    (fields _ (fun j lo hi al => shield e away j ⟨j,by omega,hi,al,rfl⟩ (by omega)))
  obtain ⟨u,ru,hu,mu⟩ := afterFinishYes e hd
  rw [← mu] at post
  exact ⟨u,⟨_,.next ⟨rfl,(ra.append rb).append rg⟩ (.next ⟨rfl,rd⟩ (.next ⟨rfl,ru⟩ (.done _)))⟩,hu,post⟩

end Libp2p.YamuxFrame.X86_64
