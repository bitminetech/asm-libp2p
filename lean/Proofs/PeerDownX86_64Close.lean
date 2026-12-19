import Requirements.PeerDownX86_64Closing
import Proofs.PeerDownX86_64Returning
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


theorem closePeer (e : Boundary rights c s) (h : At c s t (c.base+181))
    (d : Stable (staged c) s.mem t.mem) (slots : Slots c s t.mem) :
    ∃ a b m z u, CloseRun rights c t a b m z u ∧ CloseEntry rights c m ∧
      CloseValue c t a b m u ∧ ScoreMeshLeave.X86_64.ABI s u ∧ Same c s u.mem := by
  obtain ⟨a,first,ha,ma,fa,state,req,peer⟩ := unlink e h slots
  have dA := unlinkFrame (t:=t) (u:=a) e ma
  have clean := widen dA Args.unlinkedClean
  have slotsA := cleanSlots (t:=t) (u:=a) e clean slots
  have old := keepOriginal (t:=t) (u:=a) e dA (sourceWords (t:=t) e d)

  by_cases keep : retained c.a.q
  · obtain ⟨b,second,hb,mb,fb,rb,pb,delay⟩ :=
      preserve e ha state req peer old keep.1 keep.2
    have oldB : Original c.a (peek b.mem) := by rw [mb];exact old
    have slotsB : Slots c s b.mem := (by rw [mb];exact slotsA)

    obtain ⟨z,third,hz,mz,fz⟩ := retain e hb rb pb delay oldB keep
    have dZ := retainFrame (t:=b) (u:=z) e mz
    obtain ⟨u,last,abi,status,final,fu⟩ :=
      finish e hz (cleanSlots (t:=b) (u:=z) e dZ slotsB)
    refine ⟨a,b,b,z,u,⟨first,?_,?_,last⟩,fun no => (no keep).elim,
      ⟨by dsimp only [detach];exact ma,mb,?_,?_,status,fu.trans (fz.trans (fb.trans fa))⟩,abi,(by rw [final];exact same (c:=c) (s:=s) hz.stable)⟩
    · rw [choice,if_pos keep];exact second
    · rw [if_pos keep];exact ⟨rfl,third⟩
    · rw [if_pos keep]
    · rw [reference,if_pos keep];exact final.trans mz
  · have decline : ∃ b, Segment rights c.base a (choice c) b ∧ At c s b (c.base+289) ∧
      b.mem = a.mem ∧ b.mxcsr = a.mxcsr ∧ ptr b = c.a.state ∧ arg b = c.a.request ∧ b.regs.rdx = c.a.peer := by
      by_cases off : c.a.q.departure.scoring = 0
      · rw [choice,if_neg keep,if_pos off]
        exact disabled e ha state req peer old off
      · rw [choice,if_neg keep,if_neg off]
        exact expired e ha state req peer old off (by
          apply Classical.byContradiction
          intro ne
          exact keep ⟨off,ne⟩)
    obtain ⟨b,second,hb,mb,fb,sb,rb,pb⟩ := decline
    have oldB : Original c.a (peek b.mem) := by rw [mb];exact old
    have slotsB : Slots c s b.mem := (by rw [mb];exact slotsA)

    obtain ⟨m,z,third,entry,ports,run,hz,fz,_,mz,slotsZ,d1,d2,mem⟩ :=
      release e hb sb rb pb slotsB oldB
    obtain ⟨u,last,abi,status,final,fu⟩ := finish e hz slotsZ
    refine ⟨a,b,m,z,u,⟨first,second,?_,last⟩,fun _ => ⟨entry,ports⟩,
      ⟨by dsimp only [detach];exact ma,mb,?_,?_,status,fu.trans (fz.trans (fb.trans fa))⟩,abi,(by rw [final];exact same (c:=c) (s:=s) hz.stable)⟩
    · rw [if_neg keep];exact ⟨third,run⟩
    · rw [if_neg keep];exact mem
    · rw [reference,if_neg keep];exact final.trans mz


end Libp2p.PeerDown.X86_64
