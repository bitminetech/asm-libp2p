import Proofs.QuicEmitX86_64Invariant
namespace Libp2p.QuicEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}


theorem preservedLocal (e : Boundary r b s q initial) (h : Agree (working s q) m n) (j : Nat) (hj : j+8 ≤ 32) :
    read n (frame s+word j) = read m (frame s+word j) := by
  apply readAside h
  intro x hx
  have loc := stackStore s j (by omega) _ hx
  obtain ⟨k,hk,rfl⟩ := hx
  rintro (⟨l,hl,eq⟩|⟨l,hl,eq⟩|h)
  · simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (32 : Word).toNat = 32 by decide] at this
    omega
  · simp only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (-(88 : Word)).toNat = 2^64-88 by decide] at this
    omega
  · exact e.stackApart _ loc (.inl h)

theorem carry (e : Boundary r b s q initial) (mem : Agree (working s q) u.mem t.mem) (retSite : z.phase ≠ .out0 ∧ z.phase ≠ .out1) (k : kept s u) (regs : registers s q u z)
    (pr : ChunkTake.X86_64.Preserved u t) : kept s t ∧ registers s q t z := by
  obtain ⟨⟨bx,bp,r12,r13,_,r15,fs,gs,xm,mx,mm⟩,_⟩ := pr
  obtain ⟨fs',gs',xm',mx',mm'⟩ := k
  obtain ⟨conn,stream,output,state,flags,wire,extraU⟩ := regs
  have f := preservedLocal e mem 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at f
  refine ⟨⟨fs.trans fs',gs.trans gs',xm.trans xm',mx.trans mx',mm.trans mm'⟩,
    bx.trans conn,bp.trans stream,r13.trans output,r15.trans state,f.trans flags,
    (preservedLocal e mem 8 (by decide)).trans wire,?_⟩
  obtain ⟨p,c⟩ := z
  cases p <;> simp only [extra,ne_eq,not_true_eq_false,reduceCtorEq,and_false,false_and] at retSite extraU ⊢
  case handleRet => exact r12.trans extraU
  all_goals first | exact True.intro | exact (preservedLocal e mem 16 (by decide)).trans extraU

theorem continueCall (entry : Boundary r b s q initial) {e : Edge} {j : Job}
    (path : Prefix q initial rs e.src) (ok : e.ok q) (called : e.job q = some j)
    (st : Stable (rest s q) (spills s) u.mem)
    (k : kept s u) (regs : registers s q u (e.dst q))
    (args : Args (instanceAt b s q e j) u)
    (pack : packed (instanceAt b s q e j) (read u.mem) (second (instanceAt b s q e j)))
    (mem : Agree (scratch s) (beforeCall s q rs e) u.mem) :
    ∃ t, Child r (instanceAt b s q e j) u t ∧
      Inv b s q initial (rs ++ e.work q) (e.dst q) t := by
  have pre : PreCall s q rs e (instanceAt b s q e j) u :=
    ⟨foot st,args,pack,mem⟩
  obtain ⟨t,child,⟨back,pc,status⟩,writes,receipt,result⟩ :=
    bridge entry path ok called pre
  have st' : Stable (rest s q) (spills s) t.mem :=
    chain st (weaken writes (childRest s q))
  have retSite : (e.dst q).phase ≠ .out0 ∧ (e.dst q).phase ≠ .out1 := by
    obtain ⟨op,c⟩ := e
    cases op <;> simp only [Edge.job,reduceCtorEq] at called <;> simp [Edge.dst]
  have regs' := carry entry writes retSite k regs back
  have sp : t.regs.rsp = frame s := by
    have h : u.regs.rsp = frame s-8 := args.2.2.1
    rw [back.2.2.1,h,BitVec.sub_add_cancel]
  have live := back.2.2.2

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

end Libp2p.QuicEmit.X86_64
