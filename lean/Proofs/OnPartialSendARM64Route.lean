import Proofs.OnPartialSendARM64Find
import Proofs.OnPartialSendARM64Inspect
import Proofs.OnPartialSendARM64Subscription
import Proofs.OnPartialSendARM64Choice
import Proofs.OnPartialSendARM64Launch
namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


def Completes (b : Word) (s : State) (q : Request) (t : State) (xs : List Block) :=
  ∃ v, Chain b s q t v xs ∧ Done b s v q

theorem prepend {xs : List Block} {k : Block}
    (run : Piece b s q t u k) (rest : Completes b s q u xs) :
    Completes b s q t (k::xs) := by
  obtain ⟨v,done,h⟩ := rest
  exact ⟨v,⟨u,run,done⟩,h⟩

theorem fallbackRun (e : CallBoundary b s q) (good : approved q) (empty : ¬includeMessage q)
    (d : Live s t (b+196)) (mem : t.mem = ready s q) :
    Completes b s q t (fallback q) := by
  obtain ⟨u,part,h,m,input⟩ := inspectMeta e d mem
  unfold fallback
  refine prepend (u:=u) part ?_
  by_cases z : metaLen q = 0
  · rw [if_pos z] at h ⊢
    exact unchanged e h m (readySafe s q) (by simp [selection,good,empty,z])
  rw [if_neg z] at h ⊢
  obtain ⟨w,short,dw,mw,argw⟩ := chooseMeta e h m input
  refine prepend (u:=w) short ?_
  exact launchRun e dw mw (f:=false) (by rw [selection,if_pos good,if_neg empty,if_pos z]) argw

theorem subscribedRun (e : CallBoundary b s q) (good : approved q) (nonzero : msg q ≠ 0) (hit : found q)
    (d : Live s t (b+140)) (mem : t.mem = located s q)
    (value : t.readReg64 .x3 = topic q) :
    Completes b s q t (subscribedPath q) := by
  obtain ⟨u,pa,h,m,p,v,x,y⟩ := grid e d mem value
  obtain ⟨w,pb,k,n,addr⟩ := gridAddr e h m v p x y
  obtain ⟨z,pz,dz,mz⟩ := checkMembership e k n addr good.2.1 hit
  have path : Part b s q subscriptionPath t z := combine (combine pa pb) pz
  have endMem : z.mem = ready s q := by rw [ready,if_neg nonzero,mz]
  unfold subscribedPath
  refine prepend (u:=z) path ?_
  by_cases wantsMsg : q.membership &&& 8#64 = 0#64
  · have nw : ¬wants q := fun want => want wantsMsg
    rw [if_neg nw]
    rw [if_pos wantsMsg] at dz
    exact fallbackRun e good (fun h => nw h.2.2) dz endMem
  rw [if_pos (show wants q from wantsMsg)]
  rw [if_neg wantsMsg] at dz
  obtain ⟨v,pv,dv,mv,arg⟩ := chooseFull e dz endMem
  refine prepend (u:=v) pv ?_
  have inc : includeMessage q := ⟨nonzero,hit,wantsMsg⟩
  exact launchRun e dv mv (f:=true) (by simp [selection,good,inc]) arg

theorem searchedRun (e : CallBoundary b s q) (good : approved q) (nonzero : msg q ≠ 0)
    (d : Live s t (b+116)) (mem : t.mem = cached s q)
    (p : ptr t = ptr s) (input : arg t = arg s) :
    Completes b s q t (searched q) := by
  obtain ⟨u,part,held,site,ev⟩ := findCall e d mem p input
  obtain ⟨v,run,dv,mv⟩ := lookup e good nonzero held site ev
  obtain ⟨w,test,dw,mw,val⟩ := inspectTopic e dv mv
  unfold searched
  refine prepend (u:=u) part (prepend (u:=v) run (prepend (u:=w) test ?_))
  by_cases miss : topic q = 18446744073709551615#64
  · have no : ¬found q := fun h => h miss
    rw [if_neg no]
    rw [if_pos miss] at dw
    exact fallbackRun e good (fun a => no a.2.1) dw (by rw [ready,if_neg nonzero,mw])
  rw [if_pos (show found q from miss)]
  rw [if_neg miss] at dw
  exact subscribedRun e good nonzero miss dw mw val

end Libp2p.OnPartialSend.ARM64
