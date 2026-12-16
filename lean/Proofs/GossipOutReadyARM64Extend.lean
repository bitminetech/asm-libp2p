import Proofs.GossipOutReadyARM64Test
import Proofs.GossipOutReadyARM64Middle
namespace Libp2p.GossipOutReady.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Entry} {rs : List Entry}
theorem extendPeer (e : CallBoundary b s q) (h : AtPC s t (if advertise q = 0 then b+60 else b+52) (marked s q))
    (key : ptr t = ptr s) :
    ∃ y, Begin b s q t y ∧ AtPC s y (b+60) (started b s q) ∧ Saved s q (started b s q) := by
  have st := savedMark e
  by_cases skip : advertise q = 0
  · rw [if_pos skip] at h
    simp only [Begin,started,if_pos skip]
    exact ⟨t,rfl,h,st⟩
  rw [if_neg skip] at h
  obtain ⟨v,call,⟨ip,live,stk,ctx,regs,fp,mem⟩,state,input,link⟩ := offer e h st key
  have entry := e.extension skip v ip live stk link fp state input mem ctx
  obtain ⟨y,run,⟨pc,env,gr⟩,out,delta⟩ := extCallee entry
  have output : y.mem = started b s q := by
    simp only [started,if_neg skip]
    exact out.trans (extSent q state input stk fp link mem)
  rw [extFootprint q.ext state input stk,mem,output] at delta
  have post : AtPC s y (b+60) (started b s q) :=
    ⟨pc.trans link,(congrArg State.status env).trans live,(congrArg State.sp env).trans stk,
      env.trans ctx,fun i hi j k l => (gr i hi).trans (regs i hi j k l),
      (gr 29 (by decide)).trans fp,output⟩
  have ev := GSSendExt.ARM64.traceEq (s:=v) (t:=nested s) (b+40256) q.ext state input stk
  have keep (i : Nat) (hi : i+8 ≤ 48) :
      peek (started b s q) (frame s+word i) = peek (marked s q) (frame s+word i) :=
    kept delta (fun _ hy w => e.reserved _ (subrange i hi hy) (.inr (.inl ⟨skip,w⟩)))
  have closed : Saved s q (started b s q) :=
    ⟨thenWrite st.stable (widen delta (fun _ w => .inr (.inr (.inl ⟨skip,w⟩)))),
      (keep 0 (by decide)).trans st.fp,(keep 8 (by decide)).trans st.lr,
      (keep 16 (by decide)).trans st.state,(keep 40 (by decide)).trans st.request⟩
  refine ⟨y,?_,post,closed⟩
  rw [Begin,if_neg skip]
  exact ⟨v,call,run,ev⟩

end Libp2p.GossipOutReady.ARM64
