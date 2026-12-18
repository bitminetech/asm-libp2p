import Proofs.MplexEmitARM64Invariant
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem carry (k : kept s u) (regs : registers s q u z)
    (pr : ChunkTake.ARM64.Preserved u t) : kept s t ∧ registers s q t z := by
  obtain ⟨_,env,g⟩ := pr
  obtain ⟨am,i16,i17,i18,i31⟩ := k
  obtain ⟨conn,stream,pos,output,flags,wire,state,addr,fp,extraU⟩ := regs
  refine ⟨⟨env.trans am,
    (g 16 (by decide)).trans i16,
    (g 17 (by decide)).trans i17,
    (g 18 (by decide)).trans i18,
    (g 31 (by decide)).trans i31⟩,
    (g 19 (by decide)).trans conn,
    (g 20 (by decide)).trans stream,
    (g 21 (by decide)).trans pos,
    (g 22 (by decide)).trans output,
    (g 23 (by decide)).trans flags,
    (g 24 (by decide)).trans wire,
    (g 27 (by decide)).trans state,
    (g 28 (by decide)).trans addr,
    (g 29 (by decide)).trans fp,?_⟩
  obtain ⟨p,c⟩ := z
  cases p <;> first | exact True.intro | exact (g 26 (by decide)).trans extraU |
    exact ⟨(g 25 (by decide)).trans extraU.1,(g 26 (by decide)).trans extraU.2⟩

theorem savedPos (e : Boundary b s q initial) (d : Stable (working s q) m n) :
    n.read64 ((buffers s).args+64) = m.read64 ((buffers s).args+64) := by
  change n.read64 (frame s+128+64) = m.read64 (frame s+128+64)
  rw [show frame s+128+64 = frame s+word 192 from BitVec.add_assoc _ _ _]
  apply readAside (sameCells d)
  intro x hx
  have loc := stackStore s 192 (by decide) _ hx
  obtain ⟨k,rfl⟩ := hx
  rintro (⟨l,eq⟩|⟨l,eq⟩|h|h)
  · simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (128 : Word).toNat = 128 by decide] at this
    omega
  · simp only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (-(64 : Word)).toNat = 2^64-64 by decide] at this
    omega
  · exact e.stackApart _ loc (.inl h)
  · exact e.stackApart _ loc (.inr (.inr h))

theorem savedName (e : Boundary b s q initial) (d : Stable (working s q) u.mem t.mem)
    (given : named s q u) : named s q t := by
  intro j hj
  have bound := digitsBound q.id 20
  apply Eq.trans _ (given j hj)
  simp only [Memory.read8]
  rw [sameCells d _ ?_]
  have loc : scratch s (frame s+96+word j) :=
    .inl ⟨⟨96+j,by omega⟩,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]; rfl⟩
  rintro (⟨l,eq⟩|⟨l,eq⟩|h|h)
  · simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (96 : Word).toNat = 96 by decide,show (128 : Word).toNat = 128 by decide] at this
    omega
  · simp only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (96 : Word).toNat = 96 by decide,show (-(64 : Word)).toNat = 2^64-64 by decide] at this
    omega
  · exact e.stackApart _ loc (.inl h)
  · exact e.stackApart _ loc (.inr (.inr h))

theorem continueCall (entry : Boundary b s q initial) {e : Edge} {j : Job}
    (path : Prefix q initial rs e.src) (ok : e.ok q) (called : e.job q = some j)
    (st : Stable (rest s q) (spills s) u.mem)
    (k : kept s u) (regs : registers s q u (e.dst q))
    (args : Args (instanceAt b s q e j) u)
    (pack : packed (instanceAt b s q e j) (Memory.read64 u.mem) (buffers s).args)
    (pos : ∀ rec, j = .header rec → Memory.read64 u.mem ((buffers s).args+64) = (buffers s).pos q e.cursor)
    (nameAt : e.op = .openCall → named s q u)
    (mem : Agree (scratch s) (beforeCall s q rs e) u.mem) :
    ∃ t, Child (instanceAt b s q e j) u t ∧
      Inv b s q initial (rs ++ e.work q) (e.dst q) t := by
  have pre : PreCall s q rs e (instanceAt b s q e j) u :=
    ⟨foot st,(allChanges st).2.1,args,pack,mem⟩
  obtain ⟨t,child,⟨back,pc,status⟩,writes,receipt,result⟩ :=
    bridge entry path ok called pre
  have st' : Stable (rest s q) (spills s) t.mem :=
    thenWrite st (widen writes (childRest s q))
  have regs' := carry k regs back
  have sp : t.sp = frame s :=
    (congrArg State.sp back.2.1).trans args.2.2.1
  have live : t.status = .Running :=
    (congrArg State.status back.2.1).trans args.2.2.2.1

  have samePos := savedPos entry writes
  refine ⟨t,child,?_⟩
  obtain ⟨op,c⟩ := e
  cases op <;> simp only [Edge.job,reduceCtorEq,Option.some.injEq] at called
  all_goals subst j
  all_goals refine ⟨st',result,pc,sp,live,regs'.1,regs'.2,?_⟩
  case takeCall => exact receipt
  case openCall => exact ⟨⟨samePos.trans (pos _ rfl),receipt⟩,savedName entry writes (nameAt rfl)⟩
  all_goals exact ⟨samePos.trans (pos _ rfl),receipt⟩

end Libp2p.MplexEmit.ARM64
