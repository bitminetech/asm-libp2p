import Proofs.GsReadyRISCV64Locality
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellRoomRISCV64Steps

namespace Libp2p.GsReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 14)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem readX12 (s : Machine) (x : Address) (known : s.regs.get? .x12 = some x) :
    (rX_bits (.Regidx 12)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x known]

private theorem readX13 (s : Machine) (x : Address) (known : s.regs.get? .x13 = some x) :
    (rX_bits (.Regidx 13)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x known]

private theorem address_aligned (input : Address) (h : input.toNat % 8 = 0)
    (offset width : Nat) (widthCase : width = 4 ∨ width = 8)
    (k : offset % width = 0) : (input + BitVec.ofNat 64 offset).toNat % width = 0 := by
  rcases widthCase with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
private theorem commit_output {p : Placement} {s t10 : Machine} {base input output stop value : Address}
    (b : Boundary p s base input output stop)
    (imageHere : ImageMapped (p.view t10) base)
    (stable10 : Stable p s t10) (mem10 : t10.mem = s.mem)
    (pc10 : t10.regs.get? .PC = some (sitePC base 11))
    (out10 : t10.regs.get? .x11 = some output) (link : s.regs.get? .x1 = some stop)
    (value10 : t10.regs.get? .x12 = some value) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) t10
      (([11, 12, 13] : List (Fin 14)).map (publicEvent base input output)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) value).mem := by
  let t11 := stored base (p.physical output) value t10
  have step10 : ClosedSingle p base input output stop 11 t10 t11 :=
    closed_store b stable10 imageHere pc10 out10 value value10
  have stable11 : Stable p s t11 := (stable_patch b (stable10.put .nextPC _ rfl) value).put .PC _ rfl
  have image11 : ImageMapped (p.view t11) base := image_patched (t := prepared base 11 t10) b imageHere value
  have pc11 : t11.regs.get? .PC = some (sitePC base 12) := by
    rw [← next_pc base 11 12 (by decide)]
    exact read_put _ _ _
  let t12 := writeAdvanced base 12 t11 .x10 0#64
  have step11 : ClosedSingle p base input output stop 12 t11 t12 :=
    closed_write b stable11 image11 12 pc11 .x10 0#64 (by decide) (fun _ _ => rfl)
  have stable12 : Stable p s t12 := stable_write stable11 _ _ _ _ rfl
  have pc12 : t12.regs.get? .PC = some (sitePC base 13) := by
    rw [← next_pc base 12 13 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 13 t12 stop
  have step12 : ClosedSingle p base input output stop 13 t12 final :=
    closed_return b stable12 image11 13 pc12 rfl ((stable12.1.registers .x1 rfl).trans link)
  have e10 : observe base (siteAt 11) t10 = publicEvent base input output 11 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t10.regs.get? .x11)) = _
    rw [out10, Option.map_some, BitVec.add_zero]
    rfl
  have replay := step10.cons (step11.cons (step12.cons (ClosedExecution.done final (read_put _ _ _))))
  rw [e10] at replay
  refine ⟨final, replay, stable_branch stable12 _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [final, t12, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · exact patchWord_mem_congr (prepared base 11 t10) s _ _ mem10

private theorem execute_jump (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + 4 = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL 4 (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (4 : BitVec 21) = 4 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]

private theorem zero_tail {p : Placement} {s t : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (stable : Stable p s t) (same : t.mem = s.mem)
    (imageHere : ImageMapped (p.view s) base) (pc : t.regs.get? .PC = some (sitePC base 10))
    (outputArg : s.regs.get? .x11 = some output) (link : s.regs.get? .x1 = some stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) t
      ([10, 11, 12, 13].map (publicEvent base input output)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) 0).mem := by
  let next := writeAdvanced base 10 t .x12 0#64
  have loaded := MemStable.image same imageHere
  have writeZero : ClosedSingle p base input output stop 10 t next :=
    closed_write b stable loaded 10 pc .x12 0#64 (by decide) (fun _ _ => rfl)
  have stableNext : Stable p s next := stable_write stable _ _ _ _ rfl
  have pcNext : next.regs.get? .PC = some (sitePC base 11) := by
    rw [← next_pc base 10 11 (by decide)]; exact read_put _ _ _
  obtain ⟨final, tail, kept, status, memory⟩ := commit_output (t10 := next) (value := 0#64) b (MemStable.image (show next.mem = s.mem from same) imageHere)
    stableNext (show next.mem = s.mem from same) pcNext
    ((stableNext.1.registers .x11 rfl).trans outputArg) link
    (by simp (disch := decide) only [next, writeAdvanced, finishAt, prepared, read_put, read_put_other])
  exact ⟨final, writeZero.cons tail, kept, status, memory⟩

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem invoke {p : Placement} {s : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (inputArg : s.regs.get? .x10 = some input)
    (outputArg : s.regs.get? .x11 = some output)
    (link : s.regs.get? .x1 = some stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) s
      (publicTrace base input output (accessClass p s input)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (result p s input)).mem := by
  let stateWord := peerState p s input
  let state := extend_value true stateWord
  let flags := peerFlags p s input
  let masked := flags &&& 2
  let stream := peerStream p s input
  let plus := stream + 1
  let bit := ShellRoom.RISCV64.borrow 0 plus
  have stateOne : state = 1 ↔ stateWord = 1 := by
    change stateWord.setWidth 64 = 1 ↔ stateWord = 1
    bv_omega
  have maskZero : masked = 0 ↔ flags.getLsbD 1 = false := by
    change flags &&& 2#64 = 0 ↔ _
    rw [flags_mask]
    cases flags.getLsbD 1 <;> decide
  let t1 := writeAdvanced base 0 s .x12 state
  have loadState : ClosedSingle p base input output stop 0 s t1 := by
    exact closed_state_load b (Stable.refl p s) rfl imageHere 0 entry inputArg 4 (by decide)
      .state (address_aligned input b.inputAligned 4 4 (.inl rfl) (by decide))
      rfl (.Regidx 12) .x12 (by decide) rfl rfl (fun _ _ => rfl)
  have stable1 : Stable p s t1 := stable_write (Stable.refl p s) _ _ _ _ rfl
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]; exact read_put _ _ _
  let t2 := writeAdvanced base 1 t1 .x13 1#64
  have loadOne : ClosedSingle p base input output stop 1 t1 t2 :=
    closed_write b stable1 imageHere 1 pc1 .x13 1#64 (by decide) (fun _ _ => rfl)
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]; exact read_put _ _ _
  have gateState := closed_control b stable2 imageHere 2 pc2 (decide (state ≠ 1))
    (sitePC base 10) (by
      intro m regs profile
      have ran := VarintGet.RISCV64.execute_bne m (sitePC base 2) state 1#64 (.Regidx 12) (.Regidx 13)
        20 (sitePC base 10)
        (by rw [regs]; simpa [prepared, read_put_other _ _ _ _ (by decide : .PC ≠ .nextPC)] using pc2)
        (readX12 _ _ (by rw [regs]; simp (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
        (readX13 _ _ (by rw [regs]; simp (disch := decide) only [t2, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
        (by change base + 6 + 20 = base + 26; rw [BitVec.add_assoc]; rfl)
        (Libp2p.VarintLength.RISCV64.aligned_offset base b.even 26 (by decide)) profile.1
      simpa using ran)
  have e0 : observe base (siteAt 0) s = publicEvent base input output 0 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 4#64, 4)) (s.regs.get? .x10)) = _
    rw [inputArg]; rfl
  have e1 : observe base (siteAt 1) t1 = publicEvent base input output 1 := rfl
  have e2 : observe base (siteAt 2) t2 = publicEvent base input output 2 := rfl
  by_cases connected : stateWord = 1
  · rw [decide_eq_false (fun apart => apart (stateOne.mpr connected))] at gateState
    simp only [Bool.false_eq_true, if_false] at gateState
    let t3 := fallthrough base 2 t2
    have stable3 : Stable p s t3 := stable_fallthrough stable2 _ _
    have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
      rw [← next_pc base 2 3 (by decide)]; exact read_put _ _ _
    have input3 : t3.regs.get? .x10 = some input := by
      simpa (disch := decide) only [t3, t2, t1, fallthrough, writeAdvanced, finishAt, prepared, read_put_other] using inputArg
    let t4 := writeAdvanced base 3 t3 .x12 flags
    have loadFlags : ClosedSingle p base input output stop 3 t3 t4 :=
      closed_load b stable3 rfl imageHere 3 pc3 input3 72 (by decide)
        .flags (address_aligned input b.inputAligned 72 8 (.inr rfl) (by decide))
        rfl (.Regidx 12) .x12 (by decide) rfl rfl (fun _ _ => rfl)
    have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
    have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
      rw [← next_pc base 3 4 (by decide)]; exact read_put _ _ _
    let t5 := writeAdvanced base 4 t4 .x12 masked
    have andFlags : ClosedSingle p base input output stop 4 t4 t5 := by
      apply closed_write b stable4 imageHere 4 pc4 .x12 masked (by decide)
      intro m regs
      apply ShellSize.RISCV64.execute_andi (value := flags)
      · exact readX12 _ _ (by rw [regs]; simp (disch := decide) only [t4, writeAdvanced, finishAt, prepared, read_put, read_put_other])
      · rfl
    have stable5 : Stable p s t5 := stable_write stable4 _ _ _ _ rfl
    have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
      rw [← next_pc base 4 5 (by decide)]; exact read_put _ _ _
    have gateFlags := closed_control b stable5 imageHere 5 pc5 (decide (masked = 0))
      (sitePC base 10) (by
        intro m regs profile
        have ran := VarintGet.RISCV64.execute_beq m (sitePC base 5) masked 0 (.Regidx 12) (.Regidx 0)
          12 (sitePC base 10)
          (by rw [regs]; simpa [prepared, read_put_other _ _ _ _ (by decide : .PC ≠ .nextPC)] using pc5)
          (readX12 _ _ (by rw [regs]; simp (disch := decide) only [t5, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
          rfl
          (by change base + 14 + 12 = base + 26; rw [BitVec.add_assoc]; rfl)
          (Libp2p.VarintLength.RISCV64.aligned_offset base b.even 26 (by decide)) profile.1
        simpa using ran)
    have e3 : observe base (siteAt 3) t3 = publicEvent base input output 3 := by
      change Observation.mk _ _ (Option.map (fun a => (a + 72#64, 8)) (t3.regs.get? .x10)) = _
      rw [input3]; rfl
    have e4 : observe base (siteAt 4) t4 = publicEvent base input output 4 := rfl
    have e5 : observe base (siteAt 5) t5 = publicEvent base input output 5 := rfl
    by_cases openFlag : flags.getLsbD 1 = true
    · rw [decide_eq_false (fun zero => Bool.noConfusion ((maskZero.mp zero).symm.trans openFlag))] at gateFlags
      simp only [Bool.false_eq_true, if_false] at gateFlags
      let t6 := fallthrough base 5 t5
      have stable6 : Stable p s t6 := stable_fallthrough stable5 _ _
      have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
        rw [← next_pc base 5 6 (by decide)]; exact read_put _ _ _
      have input6 : t6.regs.get? .x10 = some input := by
        change t6.regs.get? .x10 = some input
        simpa (disch := decide) only [t6, t5, t4, t3, t2, t1, fallthrough, writeAdvanced, finishAt, prepared, read_put_other] using inputArg
      let t7 := writeAdvanced base 6 t6 .x12 stream
      have loadStream : ClosedSingle p base input output stop 6 t6 t7 :=
        closed_load b stable6 rfl imageHere 6 pc6 input6 80 (by decide)
          .stream (address_aligned input b.inputAligned 80 8 (.inr rfl) (by decide))
          rfl (.Regidx 12) .x12 (by decide) rfl rfl (fun _ _ => rfl)
      have stable7 : Stable p s t7 := stable_write stable6 _ _ _ _ rfl
      have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
        rw [← next_pc base 6 7 (by decide)]; exact read_put _ _ _
      let t8 := writeAdvanced base 7 t7 .x12 plus
      have addStream : ClosedSingle p base input output stop 7 t7 t8 := by
        apply closed_write b stable7 imageHere 7 pc7 .x12 plus (by decide)
        intro m regs
        apply ShellSize.RISCV64.execute_addi (value := stream)
        · exact readX12 _ _ (by rw [regs]; simp (disch := decide) only [t7, writeAdvanced, finishAt, prepared, read_put, read_put_other])
        · rfl
      have stable8 : Stable p s t8 := stable_write stable7 _ _ _ _ rfl
      have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
        rw [← next_pc base 7 8 (by decide)]; exact read_put _ _ _
      let t9 := writeAdvanced base 8 t8 .x12 bit
      have setBit : ClosedSingle p base input output stop 8 t8 t9 := by
        apply closed_write b stable8 imageHere 8 pc8 .x12 bit (by decide)
        intro m regs
        apply ShellRoom.RISCV64.execute_sltu (x := 0) (y := plus)
        · rfl
        · exact readX12 _ _ (by rw [regs]; simp (disch := decide) only [t8, writeAdvanced, finishAt, prepared, read_put, read_put_other])
        · rfl
      have stable9 : Stable p s t9 := stable_write stable8 _ _ _ _ rfl
      have pc9 : t9.regs.get? .PC = some (sitePC base 9) := by
        rw [← next_pc base 8 9 (by decide)]; exact read_put _ _ _
      let t11 := jumpAdvanced base 9 t9 (sitePC base 11)
      have skipZero : ClosedSingle p base input output stop 9 t9 t11 := by
        apply closed_control b stable9 imageHere 9 pc9 true (sitePC base 11)
        intro m regs profile
        apply execute_jump m (sitePC base 9) (sequentialTarget base 9)
        · rw [regs]
          simpa [prepared, read_put_other _ _ _ _ (by decide : .PC ≠ .nextPC)] using pc9
        · rw [regs]
          exact read_put _ _ _
        · change base + 24 + 4 = base + 28
          rw [BitVec.add_assoc]
          rfl
        · exact Libp2p.VarintLength.RISCV64.aligned_offset base b.even 28 (by decide)
        · exact profile.1
      have stable11 : Stable p s t11 := stable_branch stable9 _ _ _
      have pc11 : t11.regs.get? .PC = some (sitePC base 11) := read_put _ _ _
      have readyBit : bit = result p s input := by
        have positive : (0 : Address) < plus ↔ stream ≠ -1 := by
          have adjusted : plus = 0 ↔ stream = -1 := sentinel stream
          have less : (0 : Address) < plus ↔ plus ≠ 0 := by bv_omega
          exact less.trans (not_congr adjusted)
        change ShellRoom.RISCV64.borrow 0 plus = reference stateWord flags stream
        unfold ShellRoom.RISCV64.borrow reference
        by_cases openStream : stream = -1
        · rw [if_neg (fun live => positive.mp live openStream)]
          simp [openStream]
        · rw [if_pos (positive.mpr openStream)]
          exact (if_pos ⟨connected, openFlag, openStream⟩).symm
      have value : t11.regs.get? .x12 = some (result p s input) := by
        rw [← readyBit]
        simp (disch := decide) only [t11, t9, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
      obtain ⟨final, tail, kept, status, memory⟩ := commit_output (t10 := t11) b imageHere stable11 rfl pc11
        ((stable11.1.registers .x11 rfl).trans outputArg) link value
      have e6 : observe base (siteAt 6) t6 = publicEvent base input output 6 := by
        change Observation.mk _ _ (Option.map (fun a => (a + 80#64, 8)) (t6.regs.get? .x10)) = _
        rw [input6]; rfl
      have e7 : observe base (siteAt 7) t7 = publicEvent base input output 7 := rfl
      have e8 : observe base (siteAt 8) t8 = publicEvent base input output 8 := rfl
      have e9 : observe base (siteAt 9) t9 = publicEvent base input output 9 := rfl
      have run := loadState.cons (loadOne.cons (gateState.cons (loadFlags.cons (andFlags.cons
        (gateFlags.cons (loadStream.cons (addStream.cons (setBit.cons (skipZero.cons tail)))))))))
      rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9] at run
      refine ⟨final, ?_, kept, status, memory⟩
      have kind : accessClass p s input = 2 := by
        change readClass stateWord flags = 2
        unfold readClass
        rw [if_neg (fun apart => apart connected), if_pos openFlag]
      rw [kind]
      exact run
    · have zero := maskZero.mpr (Bool.eq_false_iff.mpr openFlag)
      rw [decide_eq_true zero, if_pos rfl] at gateFlags
      let t10 := jumpAdvanced base 5 t5 (sitePC base 10)
      have stable10 : Stable p s t10 := stable_branch stable5 _ _ _
      have pc10 : t10.regs.get? .PC = some (sitePC base 10) := read_put _ _ _
      obtain ⟨final, tail, kept, status, memory⟩ := zero_tail b stable10 rfl imageHere pc10 outputArg link
      have run := loadState.cons (loadOne.cons (gateState.cons (loadFlags.cons (andFlags.cons (gateFlags.cons tail)))))
      rw [e0,e1,e2,e3,e4,e5] at run
      have kind : accessClass p s input = 1 := by
        change readClass stateWord flags = 1
        unfold readClass
        rw [if_neg (fun apart => apart connected), if_neg openFlag]
      have value : result p s input = 0 := by
        change reference stateWord flags stream = 0
        unfold reference
        exact if_neg (fun passed => openFlag passed.2.1)
      rw [kind, value]
      exact ⟨final, run, kept, status, memory⟩
  · have rejected : state ≠ 1 := fun equal => connected (stateOne.mp equal)
    rw [decide_eq_true rejected, if_pos rfl] at gateState
    let t10 := jumpAdvanced base 2 t2 (sitePC base 10)
    have stable10 : Stable p s t10 := stable_branch stable2 _ _ _
    have pc10 : t10.regs.get? .PC = some (sitePC base 10) := read_put _ _ _
    obtain ⟨final, tail, kept, status, memory⟩ := zero_tail b stable10 rfl imageHere pc10 outputArg link
    have run := loadState.cons (loadOne.cons (gateState.cons tail))
    rw [e0,e1,e2] at run
    have kind : accessClass p s input = 0 := by
      change readClass stateWord flags = 0
      unfold readClass
      rw [if_pos connected]
    have value : result p s input = 0 := by
      change reference stateWord flags stream = 0
      unfold reference
      exact if_neg (fun passed => connected passed.1)
    rw [kind, value]
    exact ⟨final, run, kept, status, memory⟩

end Libp2p.GsReady.RISCV64
