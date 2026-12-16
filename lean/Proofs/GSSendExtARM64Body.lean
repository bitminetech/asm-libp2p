import Proofs.GSSendExtARM64Resume
namespace Libp2p.GSSendExt.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem executeBody (e : CallBoundary b s q)
    (start : Start s t (if q.enabled = 0 then b+108 else b+24)) :
    ∃ u, Body b s t u q ∧ AtPC s u (b+108) (result b s q) ∧ Closed s q (result b s q) := by
  by_cases en : q.enabled = 0
  · rw [if_pos en] at start
    have eq : result b s q = spills s := by rw [result,reference,if_pos en]
    rw [eq]
    exact ⟨t,by rw [Body,if_pos en],start.1,unchanged _ _⟩
  rw [if_neg en] at start
  obtain ⟨x,first,args⟩ := reserveRun e start
  obtain ⟨y,bd1,run1,returned,z⟩ := allocatedRun e args
  obtain ⟨v,second,ready⟩ := check e z returned
  have tr1 : GSRpc.ARM64.events (b+7600) x (rpc q) = rpcEvents b s q :=
    GSRpcTrace (t:=nested s) _ _ args.state args.request args.stack
  have entry1 : Passed s x (b+44) := ⟨args.state,args.request,args.stack,args.link⟩
  simp only [Body,if_neg en]
  by_cases skip : place q = 0
  · rw [if_pos skip] at ready
    have eq : result b s q = allocated b s q := by
      simp only [result,reference,en,skip,↓reduceIte,allocated,saved]
    rw [eq]
    refine ⟨v,⟨x,y,v,first,entry1,bd1,tr1,run1,second,?_⟩,ready.1,?_⟩
    · rw [Dispatch,if_pos skip]
    · exact thenWrite (savedWork s q) z.stable
  rw [if_neg skip] at ready
  obtain ⟨w,third,arg2⟩ := send e z skip ready
  obtain ⟨u,bd2,run2,done,closed⟩ := published e arg2 z en skip
  have tr2 : GSPush.ARM64.events (b-44320) w q.push = pushEvents b s q :=
    GSPushTrace (t:=nested s) _ _ arg2.state arg2.request arg2.stack
  have entry2 : Passed s w (b+108) := ⟨arg2.state,arg2.request,arg2.stack,arg2.link⟩
  have eq : result b s q = publish b s q (filled b s q) := by
    simp only [result,reference,en,skip,↓reduceIte,filled,allocated,saved]
  rw [eq]
  refine ⟨u,⟨x,y,v,first,entry1,bd1,tr1,run1,second,?_⟩,done,closed⟩
  rw [Dispatch,if_neg skip]
  exact ⟨w,third,entry2,bd2,tr2,run2⟩

end Libp2p.GSSendExt.ARM64
