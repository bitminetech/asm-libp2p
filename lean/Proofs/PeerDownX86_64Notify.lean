import Requirements.PeerDownX86_64Publication
import Proofs.PeerDownX86_64Close
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem notify (e : Boundary rights c s) (h : At c s t (c.base+36))
    (d : Stable (early c) s.mem t.mem) (slots : Slots c s t.mem) :
    ∃ m r a v w u, PublishRun rights c t m r a v w u ∧
      PublishEntry rights c m w ∧ PublishValue c t m r a v w u ∧
      At c s u (c.base+181) ∧ Slots c s u.mem ∧ Stable (staged c) s.mem u.mem := by
  obtain ⟨m,r,pre,entry,ports,mem,run,hr,fr,status,mr,slr,dr,count⟩ :=
    action e h d slots
  by_cases fit : ShellEvent.Fits c.a.q.action
  · rw [ShellEvent.status,if_pos fit] at status
    obtain ⟨a,first,ha,ma,fa⟩ := accepted e hr status
    have da : Stable (staged c) s.mem a.mem := by rw [ma];exact dr
    have ca : peek a.mem (c.a.actions+16) = word (ShellEvent.newCount c.a.q.action) := by
      rw [ma];exact count fit
    obtain ⟨v,w,u,second,third,jobEntry,jobPorts,mw,copy,mv,desc,job,ok,viewEq,sent,hu,fu,slu,du⟩ :=
      emit e ha da (by rw [ma];exact slr) fit ca
    refine ⟨m,r,a,v,w,u,⟨pre,run,?_⟩,⟨entry,ports,fun _ => ⟨jobEntry,jobPorts⟩⟩,
      ⟨mem,?_,mr,fu.trans (fa.trans fr),?_⟩,hu,slu,du⟩
    · rw [if_pos fit];exact ⟨first,second,third,copy⟩
    · rw [ShellEvent.status,if_pos fit];exact status
    · rw [if_pos fit]
      exact ⟨by rw [disconnected,if_pos fit],count fit,ma,mv,mw,desc,job,ok,viewEq,sent⟩
  · rw [ShellEvent.status,if_neg fit] at status
    obtain ⟨u,skip,hu,mu,fu⟩ := skipped e hr status
    refine ⟨m,r,u,u,u,u,⟨pre,run,?_⟩,⟨entry,ports,fun yes => (fit yes).elim⟩,
      ⟨mem,?_,mr,fu.trans fr,?_⟩,hu,(by rw [mu];exact slr),(by rw [mu];exact dr)⟩
    · rw [if_neg fit];exact ⟨skip,rfl,rfl,rfl⟩
    · rw [ShellEvent.status,if_neg fit];exact status
    · rw [if_neg fit];exact ⟨by rw [disconnected,if_neg fit],mu⟩


end Libp2p.PeerDown.X86_64
