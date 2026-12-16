import Proofs.PruneToARM64Middle
namespace Libp2p.PruneTo.ARM64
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

theorem callee {r : GSSendPrune.Request} (e : GSSendPrune.ARM64.CallBoundary b s r) :
    ∃ t, GSSendPrune.ARM64.Run b s t r ∧ GSSendPrune.ARM64.Preserved s t ∧
      ptr t = 0 ∧ t.mem = GSSendPrune.ARM64.result b s r ∧
      Stable (GSSendPrune.ARM64.footprint s r) s.mem t.mem := by
  obtain ⟨v,body,ready,closed⟩ := GSSendPrune.ARM64.executeBody e
  obtain ⟨t,exit,abi,status,mem⟩ := GSSendPrune.ARM64.finish e ready closed
  refine ⟨t,⟨v,body,exit⟩,abi,status,mem,?_⟩
  rw [mem]
  exact thenWrite (widen (GSSendPrune.ARM64.spilled s) (fun _ h => .inl (.inl h)))
    (widen closed (fun x z => z.elim (GSSendPrune.ARM64.workInside s r x)
      (fun a => .inl (.inr (.inr a)))))

private theorem sendEq (d : Word) (r : GSSendPrune.Request)
    (p : HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr s)
    (a : HeapFree.ARM64.arg t = HeapFree.ARM64.arg s)
    (m : t.mem = s.mem) (lk : t.readReg64 .lr = s.readReg64 .lr)
    (fp : t.readReg64 .x29 = s.readReg64 .x29) (sp : t.sp = s.sp) :
    GSSendPrune.ARM64.result d t r = GSSendPrune.ARM64.result d s r := by
  simp only [GSSendPrune.reference,GSSendPrune.ARM64.result,GSSendPrune.ARM64.spills,GSSendPrune.ARM64.reserve,
    GSSendPrune.ARM64.publish,GSSendPrune.ARM64.frame,GSSendPrune.ARM64.ptr,
    GSSendPrune.ARM64.arg,p,a,m,lk,fp,sp]

theorem invoke (e : CallBoundary b s q) (h : AtPC s t (b-6832) (convert s (seconds q) (joined s q)))
    (lk : t.readReg64 .lr = b+132) (p : ptr t = ptr s) (a : arg t = frame s+32) :
    ∃ u, GSSendPrune.ARM64.Run (b-6832) t u q.prune ∧
      GSSendPrune.ARM64.events (b-6832) t q.prune =
        GSSendPrune.ARM64.events (b-6832) (nested s) q.prune ∧
      AtPC s u (b+132) (result b s q) ∧ ptr u = 0 ∧ Saved s q (result b s q) := by
  obtain ⟨ip,live,sp,ctx,regs,fp,mem⟩ := h
  obtain ⟨u,run,⟨pc,env,keptRegs⟩,zero,mods,stable⟩ :=
    callee (e.prune _ ip live sp lk fp p a mem ctx)
  have code := GSSendPrune.ARM64.traceEq (s:=t) (t:=nested s) (b-6832) q.prune p a sp
  have out : u.mem = result b s q := by
    rw [mods]
    let v := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+132)).setMem (convert s (seconds q) (joined s q))
    change _ = GSSendPrune.ARM64.result (b-6832) v q.prune
    apply sendEq
    · exact p
    · exact a
    · exact mem
    · exact lk
    · exact fp
    · exact sp
  have inside : GSSendPrune.ARM64.footprint t q.prune = edits s q := by
    funext x
    simp only [edits,GSSendPrune.ARM64.footprint,GSSendPrune.ARM64.owned,
      GSSendPrune.ARM64.localBytes,GSSendPrune.ARM64.innerBytes,GSSendPrune.ARM64.frame,
      GSSendPrune.ARM64.requestBytes,GSSendPrune.ARM64.stateBytes,
      GSSendPrune.ARM64.ptr,GSSendPrune.ARM64.arg,
      show HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr s from p,
      show HeapFree.ARM64.arg t = frame s+32 from a,sp]
    rfl
  rw [inside,mem,out] at stable
  have ctx' := env.trans ctx
  have stk : u.sp = frame s := congrArg State.sp ctx'
  have running : u.status = .Running := (congrArg State.status env).trans live
  refine ⟨u,run,code,⟨pc.trans lk,running,stk,ctx',?_,?_,out⟩,zero,thenWrite (converted e) (widen stable (fun _ => Or.inl))⟩
  · exact fun i hi x y z => (keptRegs i hi).trans (regs i hi x y z)
  · exact (keptRegs 29 (by decide)).trans fp

end Libp2p.PruneTo.ARM64
