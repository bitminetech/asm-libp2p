import Proofs.YamuxEmitX86_64Invariant
namespace Libp2p.YamuxEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem preservedLocal (e : Boundary r b s q initial) (h : Agree (working s q) m n) (j : Nat) (hj : j+8 ≤ 32 ∨ j = 80) :
    read n (frame s+word j) = read m (frame s+word j) := by
  apply readAside h
  intro x hx
  have loc := stackStore s j (by omega) _ hx
  obtain ⟨k,hk,rfl⟩ := hx
  rintro (⟨l,hl,eq⟩|⟨l,hl,eq⟩|h|h)
  · simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (32 : Word).toNat = 32 by decide] at this
    omega
  · simp only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (-(88 : Word)).toNat = 2^64-88 by decide] at this
    omega
  · exact e.stackApart _ loc (.inl h)
  · exact e.stackApart _ loc (.inr (.inr h))

theorem carry (e : Boundary r b s q initial) (mem : Agree (working s q) u.mem t.mem) (k : kept s u) (regs : registers s q u z)
    (pr : ChunkTake.X86_64.Preserved u t) : kept s t ∧ registers s q t z := by
  obtain ⟨⟨bx,bp,r12,r13,r14,r15,fs,gs,xm,mx,mm⟩,_⟩ := pr
  obtain ⟨fs',gs',xm',mx',mm'⟩ := k
  obtain ⟨conn,stream,pos,output,addr,state,flags,wire,start,extraU⟩ := regs
  have f := preservedLocal e mem 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at f
  refine ⟨⟨fs.trans fs',gs.trans gs',xm.trans xm',mx.trans mx',mm.trans mm'⟩,
    bx.trans conn,bp.trans stream,r12.trans pos,r13.trans output,r14.trans addr,r15.trans state,f.trans flags,
    (preservedLocal e mem 8 (by decide)).trans wire,
    (preservedLocal e mem 24 (by decide)).trans start,?_⟩
  obtain ⟨p,c⟩ := z
  cases p <;> first | exact True.intro | exact (preservedLocal e mem 16 (by decide)).trans extraU

theorem savedPos (e : Boundary r b s q initial) (d : Agree (working s q) m n) :
    read n ((buffers s).args+48) = read m ((buffers s).args+48) := by
  change read n (frame s+32+48) = read m (frame s+32+48)
  rw [show frame s+32+48 = frame s+word 80 from BitVec.add_assoc _ _ _]
  exact preservedLocal e d 80 (by decide)

theorem continueCall (entry : Boundary r b s q initial) {e : Edge} {j : Job}
    (path : Prefix q initial rs e.src) (ok : e.ok q) (called : e.job q = some j)
    (st : Stable (rest s q) (spills s) u.mem)
    (k : kept s u) (regs : registers s q u (e.dst q))
    (args : Args (instanceAt b s q e j) u)
    (pack : packed (instanceAt b s q e j) (read u.mem) (buffers s).args)
    (pos : ∀ rec, j = .header rec → read u.mem ((buffers s).args+48) = (buffers s).pos q e.cursor)
    (mem : Agree (scratch s) (beforeCall s q rs e) u.mem) :
    ∃ t, Child r (instanceAt b s q e j) u t ∧
      Inv b s q initial (rs ++ e.work q) (e.dst q) t := by
  have pre : PreCall s q rs e (instanceAt b s q e j) u :=
    ⟨foot st,args,pack,mem⟩
  obtain ⟨t,child,⟨back,pc,status⟩,writes,receipt,result⟩ :=
    bridge entry path ok called pre
  have st' : Stable (rest s q) (spills s) t.mem :=
    chain st (weaken writes (childRest s q))
  have regs' := carry entry writes k regs back
  have sp : t.regs.rsp = frame s := by
    have h : u.regs.rsp = frame s-8 := args.2.2.1
    rw [back.2.2.1,h,BitVec.sub_add_cancel]
  have live := back.2.2.2

  have samePos := savedPos entry writes
  refine ⟨t,child,?_⟩
  obtain ⟨op,c⟩ := e
  cases op <;> simp only [Edge.job,reduceCtorEq,Option.some.injEq] at called
  all_goals subst j
  all_goals refine ⟨st',result,pc,sp,live,regs'.1,regs'.2,?_⟩
  case takeCall => exact receipt
  all_goals exact ⟨samePos.trans (pos _ rfl),receipt⟩

end Libp2p.YamuxEmit.X86_64
