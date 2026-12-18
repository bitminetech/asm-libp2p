import Proofs.QuicEmitARM64Invariant
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}


theorem carry (retSite : z.phase ≠ .out0 ∧ z.phase ≠ .out1) (k : kept s u) (regs : registers s q u z)
    (pr : ChunkTake.ARM64.Preserved u t) : kept s t ∧ registers s q t z := by
  obtain ⟨_,env,g⟩ := pr
  obtain ⟨am,i16,i17,i18,i31⟩ := k
  obtain ⟨conn,stream,output,flags,wire,state,fp,extraU⟩ := regs
  refine ⟨⟨env.trans am,
    (g 16 (by decide)).trans i16,
    (g 17 (by decide)).trans i17,
    (g 18 (by decide)).trans i18,
    (g 31 (by decide)).trans i31⟩,
    (g 19 (by decide)).trans conn,
    (g 20 (by decide)).trans stream,
    (g 22 (by decide)).trans output,
    (g 23 (by decide)).trans flags,
    (g 24 (by decide)).trans wire,
    (g 27 (by decide)).trans state,
    (g 29 (by decide)).trans fp,?_⟩
  obtain ⟨p,c⟩ := z
  cases p <;> simp only [extra,ne_eq,not_true_eq_false,reduceCtorEq,and_false,false_and] at retSite extraU ⊢
  case handleRet => exact (g 21 (by decide)).trans extraU
  all_goals first | exact True.intro | exact (g 25 (by decide)).trans extraU

theorem continueCall (entry : Boundary b s q initial) {e : Edge} {j : Job}
    (path : Prefix q initial rs e.src) (ok : e.ok q) (called : e.job q = some j)
    (st : Stable (rest s q) (spills s) u.mem)
    (k : kept s u) (regs : registers s q u (e.dst q))
    (args : Args (instanceAt b s q e j) u)
    (pack : packed (instanceAt b s q e j) (Memory.read64 u.mem) (second (instanceAt b s q e j)))
    (mem : Agree (scratch s) (beforeCall s q rs e) u.mem) :
    ∃ t, Child (instanceAt b s q e j) u t ∧
      Inv b s q initial (rs ++ e.work q) (e.dst q) t := by
  have pre : PreCall s q rs e (instanceAt b s q e j) u :=
    ⟨foot st,(allChanges st).2.1,args,pack,mem⟩
  obtain ⟨t,child,⟨back,pc,status⟩,writes,receipt,result⟩ :=
    bridge entry path ok called pre
  have st' : Stable (rest s q) (spills s) t.mem :=
    thenWrite st (widen writes (childRest s q))
  have retSite : (e.dst q).phase ≠ .out0 ∧ (e.dst q).phase ≠ .out1 := by
    obtain ⟨op,c⟩ := e
    cases op <;> simp only [Edge.job,reduceCtorEq] at called <;> simp [Edge.dst]
  have regs' := carry retSite k regs back
  have sp : t.sp = frame s :=
    (congrArg State.sp back.2.1).trans args.2.2.1
  have live : t.status = .Running :=
    (congrArg State.status back.2.1).trans args.2.2.2.1

  refine ⟨t,child,?_⟩
  obtain ⟨op,c⟩ := e
  cases op <;> simp only [Edge.job,reduceCtorEq,Option.some.injEq] at called
  all_goals subst j
  all_goals refine ⟨st',result,pc,sp,live,regs'.1,regs'.2,?_⟩
  all_goals
    simp [answer,Edge.dst,instanceAt,context,Job.status,reply,third,Invocation.third,buffers,
      Cursor.room,BitVec.add_assoc] at receipt status ⊢
  case resetCall => exact status
  case handleCall => exact receipt
  case roomCall => exact receipt
  all_goals exact ⟨status,receipt⟩

end Libp2p.QuicEmit.ARM64
