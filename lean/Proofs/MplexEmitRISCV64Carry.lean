import Proofs.MplexEmitRISCV64Invariant
import Proofs.MplexEmitRISCV64Recorded
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem carry (regs : registers c u z)
    (pr : ChunkTake.RISCV64.Stable p u t) : registers c t z := by
  obtain ⟨conn,stream,pos,limit,flags,wire,state,receipt,ext⟩ := regs
  have keep := pr.registers
  refine ⟨(keep .x9 rfl).trans conn,(keep .x18 rfl).trans stream,(keep .x19 rfl).trans pos,
    (keep .x20 rfl).trans limit,(keep .x21 rfl).trans flags,(keep .x22 rfl).trans wire,
    (keep .x25 rfl).trans state,(keep .x26 rfl).trans receipt,?_⟩
  obtain ⟨ph,g⟩ := z
  cases ph <;> first | exact True.intro | exact (keep .x24 rfl).trans ext |
    exact ⟨(keep .x23 rfl).trans ext.1,(keep .x24 rfl).trans ext.2⟩

theorem savedPos (e : Boundary c p s) (d : Agree p c.working u t) :
    loadWord p t (c.buffers.args+64) = loadWord p u (c.buffers.args+64) := by
  change loadWord p t (c.frame+144+64) = loadWord p u (c.frame+144+64)
  rw [show c.frame+144+64 = c.frame+word 208 from BitVec.add_assoc _ _ _]
  apply Delta.read e d (fun x hx => restOwned e x (childRest c x hx))
    (fun _ hx => .inl (framePart e (by decide) hx))
  intro x hx
  have loc := framePart e (by decide) hx
  rintro (⟨i,_,hi,eq⟩|n|st|a)
  · obtain ⟨⟨j,hj⟩,rfl⟩ := hx
    simp only [address,word,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
    omega
  · exact e.reserved _ loc (.inr (.inr (.inr n)))
  · exact e.reserved _ loc (.inl st)
  · exact e.reserved _ loc (.inr (.inr (.inl a)))

theorem savedName (e : Boundary c p s) (d : Agree p c.working u t)
    (given : named c p u) : named c p t := by
  intro j hj
  have bound := digitsBound c.q.id 20
  have loc : c.localMem.Contains (c.frame+112+word j) := by
    rw [show (112 : Word) = word 112 from rfl]
    unfold word
    rw [address_offset]
    exact region_contains_offset _ e.frameValid _ (show 112+j < 224 by omega)
  refine Eq.trans (Delta.view (P:=c.working) d ?_) (given j hj)
  intro x hx same
  have hit := e.injective _ _ (.inl loc) (restOwned e _ (childRest c _ hx)) same
  subst x
  rcases hx with ⟨i,lo,hi,eq⟩|n|st|a
  · simp only [address,word,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (112 : Word).toNat = 112 by decide] at this
    omega
  · exact e.reserved _ loc (.inr (.inr (.inr n)))
  · exact e.reserved _ loc (.inl st)
  · exact e.reserved _ loc (.inr (.inr (.inl a)))

theorem continueCall (entry : Boundary c p s) {e : Edge} {j : Job}
    (path : Prefix c.q c.initial rs e.src) (ok : e.ok c.q) (called : e.job c.q = some j)
    (fr : Frame c p s u) (regs : registers c u (e.dst c.q))
    (args : Args (c.instanceAt e j) u)
    (pack : packed (c.instanceAt e j) (loadWord p u) c.buffers.args)
    (pos : ∀ rec, j = .header rec → loadWord p u (c.buffers.args+64) = c.buffers.pos c.q e.cursor)
    (nameAt : e.op = .openCall → named c p u)
    (mem : Agree p c.scratch (beforeCall c p s rs e) u) :
    ∃ t, Child p (c.instanceAt e j) u t ∧
      Inv c p s (rs ++ e.work c.q) (e.dst c.q) t := by
  have pre : PreCall c p s rs e (c.instanceAt e j) u :=
    ⟨fr.stable,fr.delta,args,pack,mem⟩
  obtain ⟨t,child,⟨back,pc,sp,status⟩,writes,receipt,result⟩ :=
    bridge entry path ok called pre
  have stable : Stable p u t :=
    ⟨fun r hr => back.registers r (by cases r <;> first | rfl | contradiction),
      back.tags,back.effects,back.cycles,back.choices,back.ordinary⟩
  have fr' := fr.more entry (fr.stable.trans stable) (Delta.widen (P:=c.working) writes (childRest c))
  have regs' := carry regs back
  have samePos := savedPos entry writes
  refine ⟨t,child,?_⟩
  obtain ⟨op,g⟩ := e
  cases op <;> simp only [Edge.job,reduceCtorEq,Option.some.injEq] at called
  all_goals subst j
  all_goals refine ⟨fr',result,pc,sp,regs',?_⟩
  case takeCall => exact receipt
  case openCall => exact ⟨⟨samePos.trans (pos _ rfl),receipt⟩,savedName entry writes (nameAt rfl)⟩
  all_goals exact ⟨samePos.trans (pos _ rfl),receipt⟩

theorem modelMove (c : Call) (p : Mapping) (s : Machine) (rs : List Record) (e : Edge)
    (ok : e.ok c.q) (plain : e.job c.q = none) :
    model c p s (rs ++ e.work c.q) (e.dst c.q) =
      edits (writer p c.buffers) c.buffers c.q e (model c p s rs e.src) :=
  move _ _ _ _ _ _ ok plain

theorem modelCall (c : Call) (p : Mapping) (s : Machine) (rs : List Record) (e : Edge) :
    beforeCall c p s rs e = model c p s rs e.src :=
  prepare _ _ _ _ _ _

theorem readState (e : Boundary c p s) (h : Agree p c.scratch m n) (k : Nat) (fit : Fits c.q k) :
    loadWord p n (c.state+word k) = loadWord p m (c.state+word k) := by
  apply Delta.read e h (scratchOwned c) (fun _ x => .inr (.inl (statePart e fit x)))
  intro a hx
  rintro (g|g)
  · exact e.disjoint _ (statePart e fit hx) g
  · exact (e.nestedApart _ g).1 (statePart e fit hx)
theorem fields (e : Boundary c p s) (path : Prefix c.q c.initial rs z) (go : BeforeFinish z.phase)
    (h : Agree p c.scratch (model c p s rs z) n) :
    Metadata (loadWord p n) (c.buffers) c.q z.cursor := by
  have md := e.view.cursors _ _ path go
  have eq := readState e h
  have head (item : Chunk) (xs : List Chunk) (he : z.cursor.queue  = item::xs) :=
    (headFacts (e.valid _ _ path) he).2.2
  have v := e.valid _ _ path
  refine ⟨?_,?_,?_⟩
  · have got := (eq _ (streamField v 88 (by decide) (by decide))).trans (by simpa only [Call.buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.head : _ = z.cursor.head)
    simpa only [Call.buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · intro item xs he
    have got := (eq _ ((head item xs he).1)).trans (by simpa only [Call.buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.length item xs he : _ = item.length)
    simpa only [Call.buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got
  · intro item xs he
    have got := (eq _ ((head item xs he).2)).trans (by simpa only [Call.buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word,model] using md.sent item xs he : _ = item.sent)
    simpa only [Call.buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_toNat,word] using got

end Libp2p.MplexEmit.RISCV64
