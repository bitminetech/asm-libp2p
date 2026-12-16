import Proofs.YamuxStreamRISCV64Writes
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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

theorem previousAddr (c : Call) :
    c.state + StreamNew.previous c.q.stream + 120 = c.state + word ((StreamNew.previous c.q.stream).toNat+120) := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem previousW (e : Boundary c p s) (prev : c.q.stream.head ≠ -1) :
    c.writable (c.state+StreamNew.previous c.q.stream+120) := by
  rw [previousAddr]
  have rng := StreamNew.previousRange e.valid.stream prev
  apply stateW e _ _ (by omega)
  have align := e.valid.stream.table
  have eq : StreamNew.previous c.q.stream = word (c.q.stream.streams.offset+c.q.stream.head.toNat * 368) := by
    simp [StreamNew.previous,StreamNew.word,word,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [eq,word,BitVec.toNat_ofNat]
  have := align.2.1
  omega


theorem slotValue (e : Boundary c p s) (m : Machine) :
    loadWord p (StreamNew.reference (storeWord p) c.state c.actions c.q.stream m) c.actions =
      StreamNew.slot c.q.stream := by
  have reserve := StreamNew.reserveOut (q:=c.q.stream) (p:=c.state) (out:=c.actions)
    (storeWord p) (loadWord p) (fun x => latest e x (outputW c)) m
  unfold StreamNew.reference
  split
  · exact reserve
  next nz =>
    have writes : ∀ x, Delta p c.stateMem.Contains x
        (StreamNew.link (storeWord p) c.state c.q.stream
          (StreamNew.populate (storeWord p) c.state c.q.stream x)) := by
      intro x
      have pop : Delta p c.stateMem.Contains x
          (StreamNew.populate (storeWord p) c.state c.q.stream x) := by
        unfold StreamNew.populate
        simp only
        apply Delta.set e _ (rowW e nz 112 (by decide) (by decide)) (fun _ h => rowPart e nz 112 (by decide) h)
        apply Delta.set e _ (rowW e nz 120 (by decide) (by decide)) (fun _ h => rowPart e nz 120 (by decide) h)
        apply Delta.set e _ (rowW e nz 96 (by decide) (by decide)) (fun _ h => rowPart e nz 96 (by decide) h)
        apply Delta.set e _ (rowW e nz 88 (by decide) (by decide)) (fun _ h => rowPart e nz 88 (by decide) h)
        apply Delta.set e _ (rowW e nz 72 (by decide) (by decide)) (fun _ h => rowPart e nz 72 (by decide) h)
        apply Delta.set e _ (rowW e nz 64 (by decide) (by decide)) (fun _ h => rowPart e nz 64 (by decide) h)
        apply Delta.set e _ (rowW e nz 56 (by decide) (by decide)) (fun _ h => rowPart e nz 56 (by decide) h)
        apply Delta.set e _ (rowW e nz 24 (by decide) (by decide)) (fun _ h => rowPart e nz 24 (by decide) h)
        apply Delta.set e _ (rowW e nz 16 (by decide) (by decide)) (fun _ h => rowPart e nz 16 (by decide) h)
        apply Delta.set e _ (rowW e nz 8 (by decide) (by decide)) (fun _ h => rowPart e nz 8 (by decide) h)

        exact Delta.refl _ _ _
      have h := Delta.set e pop (connW e 1520 (by decide) (by decide))
        (fun _ d => ownerPart e 1520 (by decide) d) (StreamNew.index c.q.stream)
      have g := Delta.set e h (connW e 1528 (by decide) (by decide))
        (fun _ d => ownerPart e 1528 (by decide) d) (c.q.stream.count+1)
      unfold StreamNew.link
      simp only
      split
      · exact g
      next prev =>
        apply Delta.set e g (previousW e prev)
        intro a ha
        change AtByte (c.state+StreamNew.previous c.q.stream+120) 8 a at ha
        rw [previousAddr] at ha
        have := StreamNew.previousRange e.valid.stream prev
        exact statePart e (by omega) ha
    refine Eq.trans ?_ reserve
    exact Delta.read e (writes _) (fun _ g => .inr (.inl g))
      (fun _ g => .inr (.inr (.inl (outputPart e g)))) (fun _ g => e.separate _ (outputPart e g))

theorem nestedPart {x : Address} (c : Call) (h : (createCall c).owned x) : c.edits x := by
  rcases h with h|h|h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

theorem nestedStack (e : Boundary c p s) {m : Machine}
    (d : Delta p (createCall c).owned m t) (i : Nat) (hi : i+8 ≤ 80) :
    loadWord p t (c.frame+word i) = loadWord p m (c.frame+word i) :=
  Delta.read e d (fun _ h => .inr (nestedPart c h))
    (fun _ h => .inl (framePart e hi h)) (fun _ h g => e.reserved _ (framePart e hi h) (nestedPart c g))

theorem updated (e : Boundary c p s) (st : Stable p s t)
    (eq : t.mem = (creating c p s).mem)
    (entry : StreamNew.RISCV64.Boundary (createCall c) p t) :
    ∃ u, Piece c p t u .create ∧ Live c p s u 44 ∧ u.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) u ∧ loadWord p u c.actions = StreamNew.slot c.q.stream ∧
      (∀ i, i+8 ≤ 80 → loadWord p u (c.frame+word i) = loadWord p (creating c p s) (c.frame+word i)) ∧
      Delta p c.scratch (StreamNew.reference (storeWord p) c.state c.actions c.q.stream s) u := by
  obtain ⟨u,run,sy,pc,sp,_,_,me,foot⟩ := StreamNew.RISCV64.verified entry
  have stable : Stable p t u :=
    ⟨sy.registers,sy.tags,sy.effects,sy.cycles,sy.choices,sy.ordinary⟩
  have d : Delta p (createCall c).owned t u := foot
  have rest : Delta p c.rest (spills c p s) u :=
    ((createRest e).same eq).chain d (fun _ h => .inr (nestedPart c h))
  have change : Delta p (createCall c).localMem.Contains t
      (StreamNew.RISCV64.setupMem (createCall c) p t) := by
    unfold StreamNew.RISCV64.setupMem
    apply StreamNew.RISCV64.Delta.word entry _ (.inl (show (createCall c).localWord ((createCall c).frame+56) from .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (StreamNew.RISCV64.stackWord entry (show (createCall c).localWord ((createCall c).frame+56) from .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
    apply StreamNew.RISCV64.Delta.word entry _ (.inl (show (createCall c).localWord ((createCall c).frame+48) from .inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (StreamNew.RISCV64.stackWord entry (show (createCall c).localWord ((createCall c).frame+48) from .inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    apply StreamNew.RISCV64.Delta.word entry _ (.inl (show (createCall c).localWord ((createCall c).frame+40) from .inr (.inr (.inr (.inr (.inl rfl)))))) (StreamNew.RISCV64.stackWord entry (show (createCall c).localWord ((createCall c).frame+40) from .inr (.inr (.inr (.inr (.inl rfl))))))

    exact StreamNew.RISCV64.spillChange entry
  have before : Delta p (temp c) s (StreamNew.RISCV64.setupMem (createCall c) p t) :=
    ((createTemp e).same eq).chain change (fun _ g => .inl (.inr g))
  have mem : u.mem = (StreamNew.reference (storeWord p) c.state c.actions c.q.stream
      (StreamNew.RISCV64.setupMem (createCall c) p t)).mem := me
  refine ⟨u,⟨entry,run⟩,⟨st.trans stable,keepImage e (ownedChange e rest) (fun _ h => h),pc⟩,
    sp,rest,?_,?_,(streamSame e before c.q.stream).same mem⟩
  · rw [sameRead p mem]; exact slotValue e _
  · intro i hi
    rw [nestedStack e d i hi,sameRead p eq]

end Libp2p.YamuxStream.RISCV64
