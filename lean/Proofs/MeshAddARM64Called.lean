import Proofs.MeshAddARM64Memory
namespace Libp2p.MeshAdd.ARM64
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

theorem savedJoin (e : CallBoundary b s q) : Saved s q (joined s q) := by
  have d : Saved s q (spills s) := unchanged _ _
  have c0 : changes s q (cell (ptr s) q) := .inl rfl
  have d : Saved s q _ := changed d _ (q.membership ||| 2) (part e (.inr c0))
  have c1 : changes s q (cell (ptr s) q+8) := .inr (.inl rfl)
  have d : Saved s q _ := changed d _ (q.now) (part e (.inr c1))
  have c2 : changes s q (topicSlot (ptr s) q+288) := .inr (.inr (.inl rfl))
  have d : Saved s q _ := changed d _ (q.mesh+1) (part e (.inr c2))
  have c3 : changes s q ((arg s)+40) := .inr (.inr (.inr (.inl rfl)))
  have d : Saved s q _ := changed d _ (peerOffset q) (part e (.inr c3))
  have c4 : changes s q ((arg s)+48) := .inr (.inr (.inr (.inr (rfl))))
  have d : Saved s q _ := changed d _ (topicOffset q) (part e (.inr c4))
  exact d

theorem callee {r : GSSendGraft.Request} (e : GSSendGraft.ARM64.CallBoundary b s r) :
    ∃ t, GSSendGraft.ARM64.Run b s t r ∧ GSSendGraft.ARM64.Preserved s t ∧
      ptr t = 0 ∧ t.mem = GSSendGraft.ARM64.result b s r ∧
      Stable (GSSendGraft.ARM64.footprint s r) s.mem t.mem := by
  obtain ⟨v,body,ready,closed⟩ := GSSendGraft.ARM64.executeBody e
  obtain ⟨t,exit,abi,status,mem⟩ := GSSendGraft.ARM64.finish e ready closed
  refine ⟨t,⟨v,body,exit⟩,abi,status,mem,?_⟩
  rw [mem]
  exact thenWrite (widen (GSSendGraft.ARM64.spilled s) (fun _ h => .inl (.inl h)))
    (widen closed (fun x z => z.elim (GSSendGraft.ARM64.workInside s r x)
      (fun a => .inl (.inr (.inr a)))))

private theorem sendEq (d : Word) (r : GSSendGraft.Request)
    (p : HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr s)
    (a : HeapFree.ARM64.arg t = HeapFree.ARM64.arg s)
    (m : t.mem = s.mem) (lk : t.readReg64 .lr = s.readReg64 .lr)
    (fp : t.readReg64 .x29 = s.readReg64 .x29) (sp : t.sp = s.sp) :
    GSSendGraft.ARM64.result d t r = GSSendGraft.ARM64.result d s r := by
  simp only [GSSendGraft.reference,GSSendGraft.ARM64.result,GSSendGraft.ARM64.spills,GSSendGraft.ARM64.reserve,
    GSSendGraft.ARM64.publish,GSSendGraft.ARM64.frame,GSSendGraft.ARM64.ptr,
    GSSendGraft.ARM64.arg,p,a,m,lk,fp,sp]

theorem invoke (e : CallBoundary b s q) (h : AtPC s t (b-9984) (joined s q))
    (lk : t.readReg64 .lr = b+112) (p : ptr t = ptr s) (a : arg t = arg s) :
    ∃ u, GSSendGraft.ARM64.Run (b-9984) t u q.graft ∧
      GSSendGraft.ARM64.events (b-9984) t q.graft =
        GSSendGraft.ARM64.events (b-9984) (nested s) q.graft ∧
      AtPC s u (b+112) (result b s q) ∧ ptr u = 0 ∧ Saved s q (result b s q) := by
  obtain ⟨ip,live,sp,ctx,regs,fp,mem⟩ := h
  obtain ⟨u,run,⟨pc,env,keptRegs⟩,zero,mods,stable⟩ :=
    callee (e.graft _ ip live sp lk fp p a mem ctx)
  have code := GSSendGraft.ARM64.traceEq (s:=t) (t:=nested s) (b-9984) q.graft p a sp
  have out : u.mem = result b s q := by
    rw [mods]
    let v := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+112)).setMem (joined s q)
    change _ = GSSendGraft.ARM64.result (b-9984) v q.graft
    apply sendEq
    · exact p
    · exact a
    · exact mem
    · exact lk
    · exact fp
    · exact sp
  have inside : GSSendGraft.ARM64.footprint t q.graft = edits s q := by
    funext x
    simp only [edits,GSSendGraft.ARM64.footprint,GSSendGraft.ARM64.owned,
      GSSendGraft.ARM64.localBytes,GSSendGraft.ARM64.innerBytes,GSSendGraft.ARM64.frame,
      GSSendGraft.ARM64.requestBytes,GSSendGraft.ARM64.stateBytes,
      GSSendGraft.ARM64.ptr,GSSendGraft.ARM64.arg,
      show HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr s from p,
      show HeapFree.ARM64.arg t = HeapFree.ARM64.arg s from a,sp]
    rfl
  rw [inside,mem,out] at stable
  have ctx' := env.trans ctx
  have stk : u.sp = frame s := congrArg State.sp ctx'
  have running : u.status = .Running := (congrArg State.status env).trans live
  refine ⟨u,run,code,⟨pc.trans lk,running,stk,ctx',?_,?_,out⟩,zero,thenWrite (savedJoin e) stable⟩
  · exact fun i hi x y z => (keptRegs i hi).trans (regs i hi x y z)
  · exact (keptRegs 29 (by decide)).trans fp

end Libp2p.MeshAdd.ARM64
