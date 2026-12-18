import Proofs.OnPartialSendARM64Route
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


theorem verified (e : CallBoundary b s q) :
    ∃ v, Run b s v q ∧ Done b s v q := by
  change Completes b s q s (route q)
  have early {t : State} (d : Live s t (b+232)) (mem : t.mem = staged s)
      (no : ¬approved q) : Completes b s q t finish :=
    unchanged e d mem (Stable.refl _ _) (by rw [selection,if_neg no])
  obtain ⟨a,pa,da,ma,p₁,i₁⟩ := start e
  unfold route
  refine prepend (u:=a) pa ?_
  by_cases disabled : q.enabled = 0
  · rw [if_pos disabled] at da ⊢
    exact early da ma (fun h => h.1 disabled)
  rw [if_neg disabled] at da ⊢
  obtain ⟨c,pc,dc,mc,p₂,i₂,hh,ix⟩ := lookupPeer e da ma p₁ i₁
  unfold validate
  refine prepend (u:=c) pc ?_
  by_cases range : index q < q.peers.count
  case neg =>
    rw [if_neg range]
    rw [if_pos (Nat.le_of_not_gt range)] at dc
    exact early dc mc (fun h => range (((connectedIff e.valid).mp h.2.1).1))
  rw [if_pos range]
  rw [if_neg (Nat.not_le_of_gt range)] at dc
  obtain ⟨d,pd,dd,md,p₃,i₃,ix₃,slot,ap⟩ := checkPeer e dc mc range p₂ i₂ ix hh
  unfold checked
  refine prepend (u:=d) pd ?_
  by_cases alive : q.header (row q) = expected q
  case neg =>
    have gone : ¬connected q := fun h => alive (((connectedIff e.valid).mp h).2)
    rw [if_neg gone]
    rw [if_neg alive] at dd
    exact early dd md (fun h => gone h.2.1)
  have good := (connectedIff e.valid).mpr ⟨range,alive⟩
  rw [if_pos good]
  rw [if_pos alive] at dd
  obtain ⟨v,pv,dv,mv,p₄,i₄,ix₄,sl⟩ := checkFlags e dd md range p₃ i₃ ix₃ slot ap
  unfold negotiatedPath
  refine prepend (u:=v) pv ?_
  by_cases off : q.flags &&& 64 = 0
  · have no : ¬negotiated q := fun h => h off
    rw [if_neg no]
    rw [if_pos off] at dv
    exact early dv mv (fun h => no h.2.2)
  have ok : approved q := ⟨disabled,good,off⟩
  rw [if_pos ok.2.2]
  rw [if_neg off] at dv
  obtain ⟨w,pw,dw,mw,p₅,i₅⟩ := cachePeer e dv mv p₄ i₄ ix₄ sl
  unfold eligible
  refine prepend (u:=w) pw ?_
  by_cases zero : msg q = 0
  · rw [if_pos zero] at dw ⊢
    exact fallbackRun e ok (fun h => h.1 zero) dw (by rw [ready,if_pos zero,mw])
  rw [if_neg zero] at dw ⊢
  exact searchedRun e ok zero dw mw p₅ i₅

end Libp2p.OnPartialSend.ARM64
