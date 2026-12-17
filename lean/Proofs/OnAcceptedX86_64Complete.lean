import Proofs.OnAcceptedX86_64Return
import Proofs.OnAcceptedX86_64Refuse
import Proofs.OnAcceptedX86_64Adopt
import Proofs.OnAcceptedX86_64Small
import Proofs.HeapAllocX86_64Start
import Proofs.OnAcceptedX86_64Free
namespace Libp2p.OnAccepted.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)





def Done (b : Word) (s t : Cpu) (q : Request) :=
  Preserved s t ∧ Agrees b s t q ∧ Footprint s t q

theorem conclude (e : Boundary r b s q) (d : Live s t (b+281))
    (mem : t.mem = m) (h : Stable (Rest s q) (ins s) m)
    (goal : m = result b s q) :
    ∃ v, Chain r b s q t v finish ∧ Done b s v q := by
  rw [← mem] at h
  have ch := allChanges h
  obtain ⟨v,p,abi,zero,same⟩ := restore e d ch
  refine ⟨v,⟨v,p,rfl⟩,abi,⟨zero,same.trans (mem.trans goal)⟩,?_⟩
  unfold Footprint
  rw [same]
  exact ch

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ Agrees b s t q ∧ Footprint s t q := by
  obtain ⟨x,t,pre,alloc,d,m,core,v⟩ := allocate e
  obtain ⟨u,p,l,mu,r0,r1,r2,r3,r4,r5,r6,r7⟩ := resume e d m core v
  have h := extend core
  unfold Run route
  by_cases z : offset q = 0
  · rw [if_pos z]
    rw [if_pos (show offset q = 0#64 from z)] at l
    obtain ⟨y,sp,dy,my,g2,g4,g5,g7⟩ := small e l mu h r2 r4 r5 r6 r7
    by_cases no : room q < 24
    · rw [if_pos no] at dy ⊢
      obtain ⟨w,exit,done⟩ := conclude e dy my h (by rw [result,reference,if_pos z,if_pos no])
      exact ⟨w,⟨x,pre,t,alloc,u,p,y,sp,exit⟩,done⟩
    rw [if_neg no] at dy ⊢
    have fit := Nat.le_of_not_lt no
    obtain ⟨a,part,da,ma⟩ := sendRefuse e dy my h fit g2 g4 g5 g7
    obtain ⟨w,exit,done⟩ := conclude e da ma (refuseSafe e h fit)
      (by rw [result,reference,if_pos z,if_neg no])
    exact ⟨w,⟨x,pre,t,alloc,u,p,y,sp,a,part,exit⟩,done⟩
  rw [if_neg z]
  rw [if_neg (show offset q ≠ 0#64 from z)] at l
  obtain ⟨y,cp,dy,my,g0,g2,g4,g5,g7,gen⟩ :=
    prepare e l mu h z v r0 r1 r2 r3 r4 r5 r6 r7
  have cfg := configuredRest e z h
  by_cases no : room q < 32
  · rw [if_pos no] at dy ⊢
    obtain ⟨a,f,undo,fr,df,mf,safe⟩ := releaseSlot e ⟨z,no⟩ dy my cfg g0
    obtain ⟨w,exit,done⟩ := conclude e df rfl safe
      (by rw [mf,result,reference,if_neg z]; dsimp only; rw [if_pos no]; rfl)
    exact ⟨w,⟨x,pre,t,alloc,u,p,y,cp,a,undo,f,fr,exit⟩,done⟩
  rw [if_neg no] at dy ⊢
  have fit := Nat.le_of_not_lt no
  obtain ⟨sel,tab⟩ := afterSetup e z v
  obtain ⟨a,part,da,ma⟩ := sendAdopt e dy my cfg fit g0 g2 g4 g5 g7 gen z tab sel
  obtain ⟨w,exit,done⟩ := conclude e da ma (adoptSafe e cfg fit)
    (by rw [result,reference,if_neg z]; dsimp only; rw [if_neg no]; rfl)
  exact ⟨w,⟨x,pre,t,alloc,u,p,y,cp,a,part,exit⟩,done⟩

end Libp2p.OnAccepted.X86_64
