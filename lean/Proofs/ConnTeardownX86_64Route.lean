import Models.ConnTeardownX86_64Route
import Proofs.ConnTeardownX86_64Lookup
import Proofs.ConnTeardownX86_64Takeover
import Proofs.ConnTeardownX86_64Departure
import Proofs.ConnTeardownX86_64Loop
import Proofs.ConnTeardownX86_64Report
import Proofs.ConnTeardownX86_64SearchCall
import Proofs.ConnTeardownX86_64Peers
import Proofs.ConnTeardownX86_64Seek
import Proofs.ConnTeardownX86_64Choice
import Proofs.ConnTeardownX86_64Branch2
import Models.ConnTeardownX86_64Lookup
import Proofs.ConnTeardownPrimary

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}


theorem resultEq (c : Call) (s : Cpu) :
    result c s = (0#64,clear (writeState c.a) c.a.connection
      (freeState c c.a.q.rx (outcome c (drained c s)))) := by
  unfold result reference route select outcome
  by_cases missing : c.a.q.peer = -1
  · simp only [if_pos missing,dialOutcome]
    by_cases send : report c.a.q.flags = true <;> simp only [send,if_true,if_false] <;> rfl
  by_cases second : c.a.q.primary ≠ word c.a.q.index
  · simp only [if_neg missing,if_pos second]; rfl
  by_cases alt : alternate c.a.q = 0 <;>
    simp only [if_neg missing,if_neg second,alt,if_true,if_false] <;> rfl

theorem routePeer (e : Boundary rights c s) (env : Environment rights c s)
    (h : At c s t (c.base+472)) (prev : drained c s (project c.a (view t.mem)))
    (in0 : t.regs.rdi = c.a.state) (in4 : t.regs.r8 = c.a.connection) :
    ∃ u tr, RouteRun rights c t u tr ∧ At c s u (c.base+957) ∧
      outcome c (drained c s) (project c.a (view u.mem)) := by
  obtain ⟨a,ra,ha,ma,a0,a3,a4⟩ := peerValue e h in0 in4 (env.peer.peer _ prev)
  by_cases missing : c.a.q.peer = -1
  · obtain ⟨b,rb,hb,mb,b4⟩ := unboundYes e ha a3 missing
    have pb : drained c s (project c.a (view b.mem)) := by rw [mb,ma]; exact prev
    obtain ⟨u,tr,ru,hu,pu⟩ := dial e hb pb (b4.trans a4) (env.peer.flags missing _ pb) (env.action missing)
    refine ⟨u,tr.toList,⟨b,ra.append rb,?_⟩,hu,?_⟩
    · rw [if_pos missing]; exact ⟨tr,ru,rfl⟩
    · rw [outcome,if_pos missing]; exact pu
  obtain ⟨b,rb,hb,mb,b0,b3,b4⟩ := unboundNo e ha a3 missing
  have pb : drained c s (project c.a (view b.mem)) := by rw [mb,ma]; exact prev
  obtain ⟨d,m,rd,hd,pd,td,d0,d5,d6⟩ := lookupPeer e env.peer missing hb pb
    (b0.trans a0) (b3.trans a3) (b4.trans a4)
  by_cases other : c.a.q.primary ≠ word c.a.q.index
  · obtain ⟨u,ru,hu,mu⟩ := secondaryYes e hd d5 d6 (mt (primaryTest e.geometry missing).mp other)
    refine ⟨u,[],⟨b,ra.append rb,?_⟩,hu,?_⟩
    · rw [if_neg missing]; exact ⟨d,rd,by rw [if_pos other]; exact ⟨ru,rfl⟩⟩
    · rw [outcome,if_neg missing,if_pos other,mu]; exact carry pd td.1
  have main : primary c.a.q := ⟨missing,Classical.byContradiction other⟩
  obtain ⟨f,g,rf,rg,hg,tg⟩ := startLookup e env.peer main hd pd td d0 d5 d6
  by_cases gone : alternate c.a.q = 0
  · obtain ⟨j,k,u,rj,rk,ru,hu,pu⟩ := departPeer e (env.depart main gone) main gone hg pd tg
    refine ⟨u,[(f,g),(j,k)],⟨b,ra.append rb,?_⟩,hu,?_⟩
    · rw [if_neg missing]
      refine ⟨d,rd,?_⟩
      rw [if_neg other]
      exact ⟨f,g,j,k,rf,rg,rfl,by rw [if_pos gone]; exact ⟨rj,rk,ru⟩⟩
    · rw [outcome,if_neg missing,if_neg other,if_pos gone]; exact pu
  · obtain ⟨j,k,u,rj,rk,ru,hu,pu⟩ := takeOver e (env.restart main gone) main gone hg pd tg
    refine ⟨u,[(f,g),(j,k)],⟨b,ra.append rb,?_⟩,hu,?_⟩
    · rw [if_neg missing]
      refine ⟨d,rd,?_⟩
      rw [if_neg other]
      exact ⟨f,g,j,k,rf,rg,rfl,by rw [if_neg gone]; exact ⟨rj,rk,ru⟩⟩
    · rw [outcome,if_neg missing,if_neg other,if_neg gone]; exact pu

end Libp2p.ConnTeardown.X86_64
