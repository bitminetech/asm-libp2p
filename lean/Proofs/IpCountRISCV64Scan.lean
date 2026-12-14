import Proofs.IpCountRISCV64Return

namespace Libp2p.IpCount.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellAddress.RISCV64 (aligned_at)

private theorem sequential_eq (base : Address) (i : Fin 24) (next : Fin 24)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset) :
    sequentialTarget base i = sitePC base next := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem retry_prefix {p : Placement} {s t : Machine}
    {base state query output stop cursor remaining : Address} {key : Key} {total : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 18))
    (regs : LoopRegisters t state cursor remaining key total) :
    ∃ next, Prefix p base stop state query output table count t (retryTrace base) next ∧
      Stable p s next ∧ next.mem = s.mem ∧
      next.regs.get? .PC = some (sitePC base 7) ∧
      LoopRegisters next state (cursor + 184) (remaining - 1) key total := by
  let a := writeAdvanced base 18 t .x13 (cursor + 184)
  let b := writeAdvanced base 19 a .x14 (remaining - 1)
  let c := jumpAdvanced base 20 b (sitePC base 7)
  have ha := next_cursor entry stable same pc regs.index
  have sa : Stable p s a := stable_written _ rfl stable
  have ra : LoopRegisters a state (cursor + 184) remaining key total := regs.writeCursor _ _ _
  have pca := (pc_written base 18 t .x13 (cursor + 184)).trans (congrArg some (sequential_eq base 18 19 rfl))
  have hb := next_count entry sa (show a.mem = s.mem from same) pca ra.count
  have sb : Stable p s b := stable_written _ rfl sa
  have rb : LoopRegisters b state (cursor + 184) (remaining - 1) key total := ra.writeCount _ _ _
  have pcb := (pc_written base 19 a .x14 (remaining - 1)).trans (congrArg some (sequential_eq base 19 20 rfl))
  have hc := next_jump entry sb (show b.mem = s.mem from same) pcb
  rw [observe_quiet base 18 t (by decide)] at ha
  rw [observe_quiet base 19 a (by decide)] at hb
  rw [observe_quiet base 20 b (by decide)] at hc
  exact ⟨c, ha.append (hb.append hc), stable_jump sb, same, pc_jumped _ _ _ _, rb.jump _ _ _⟩

theorem empty_prefix {p : Placement} {s t : Machine}
    {base state query output stop total : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 7)) (remaining : t.regs.get? .x14 = some 0#64)
    (value : t.regs.get? .x16 = some total) :
    ∃ next, Prefix p base stop state query output table count t [event base 7] next ∧
      Stable p s next ∧ next.mem = s.mem ∧
      next.regs.get? .PC = some (sitePC base 21) ∧ next.regs.get? .x16 = some total := by
  have step := count_branch entry stable same pc remaining
  rw [if_pos rfl, observe_quiet base 7 t (by decide)] at step
  exact ⟨_, step, stable_jump stable, same, pc_jumped _ _ _ _,
    (reg_jumped _ _ _ _ _ (by decide) (by decide)).trans value⟩

theorem nonempty_prefix {p : Placement} {s t : Machine}
    {base state query output stop cursor remaining : Address} {key : Key} {total : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 7))
    (regs : LoopRegisters t state cursor remaining key total) (present : remaining ≠ 0#64) :
    ∃ next, Prefix p base stop state query output table count t [event base 7] next ∧
      Stable p s next ∧ next.mem = s.mem ∧ LoopRegisters next state cursor remaining key total ∧
      next.regs.get? .PC = some (sitePC base 8) := by
  have step := count_branch entry stable same pc regs.count
  rw [if_neg present, observe_quiet base 7 t (by decide)] at step
  exact ⟨_, step, stable_fallthrough stable, same, regs.fall _ _,
    (pc_fallen base 7 t).trans (congrArg some (sequential_eq base 7 8 rfl))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem tested_prefix {p : Placement} {s t : Machine}
    {base state query output stop remaining : Address} {key : Key} {total : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 8)) (index : Fin count)
    (regs : LoopRegisters t state (BitVec.ofNat 64 (table + index.val * stride)) remaining key total) :
    let row := entryAt p s state (table + index.val * stride)
    ∃ next, Prefix p base stop state query output table count t (checkedTrace base
      (state + BitVec.ofNat 64 (table + index.val * stride))
      (decide (row.phase = 1#32)) (decide (row.peer.lo = key.lo)) (decide (row.peer.hi = key.hi)) (decide (row.peer.family = key.family))) next ∧
      Stable p s next ∧ next.mem = s.mem ∧
      LoopRegisters next state (BitVec.ofNat 64 (table + index.val * stride)) remaining key (total + (if qualifies key row then 1 else 0)) ∧
      next.regs.get? .PC = some (sitePC base 18) := by
  let offset := table + index.val * stride
  let cursor := BitVec.ofNat 64 offset
  let ptr := state + cursor
  let row := entryAt p s state offset
  let a := writeAdvanced base 8 t .x5 ptr
  let b := writeAdvanced base 9 a .x6 (row.phase.setWidth 64)
  have ra : LoopRegisters a state cursor remaining key total := regs.writeScratch _ _ .x5 (.inl rfl) _
  have rb : LoopRegisters b state cursor remaining key total := ra.writeScratch _ _ .x6 (.inr rfl) _
  have sa : Stable p s a := stable_written _ rfl stable
  have sb : Stable p s b := stable_written _ rfl sa
  have ha := address_step entry stable same pc regs.home regs.index
  have pca := (pc_written base 8 t .x5 ptr).trans (congrArg some (sequential_eq base 8 9 rfl))
  have pcb := (pc_written base 9 a .x6 (row.phase.setWidth 64)).trans (congrArg some (sequential_eq base 9 10 rfl))
  have pa : a.regs.get? .x5 = some ptr := read_written_same _ _ _ _ _ (by decide)
  have wb : b.regs.get? .x6 = some (row.phase.setWidth 64) := read_written_same _ _ _ _ _ (by decide)
  have borrowedPhase : Borrowed state query table count (ptr + 4#64) 4 := by
    change Borrowed state query table count (state + BitVec.ofNat 64 offset + BitVec.ofNat 64 4) 4
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .phase index
  have borrowedPeer : Borrowed state query table count (ptr + 96#64) 8 := by
    change Borrowed state query table count (state + BitVec.ofNat 64 offset + BitVec.ofNat 64 96) 8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .peer index
  have borrowedHigh : Borrowed state query table count (ptr + 104#64) 8 := by
    change Borrowed state query table count (state + BitVec.ofNat 64 offset + BitVec.ofNat 64 104) 8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .peerHigh index
  have borrowedFamily : Borrowed state query table count (ptr + 112#64) 8 := by
    change Borrowed state query table count (state + BitVec.ofNat 64 offset + BitVec.ofNat 64 112) 8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .peerFamily index
  obtain ⟨_, alignedOffset, _, bounded⟩ := Libp2p.IpCount.record_bounds entry.geometry index.isLt
  change (table + index.val * stride) % 8 = 0 at alignedOffset
  change state.toNat + (table + index.val * stride + 120) < 2^64 at bounded
  have phaseAddress : ptr + 4#64 = state + BitVec.ofNat 64 (offset + 4) := by
    change (state + BitVec.ofNat 64 offset) + BitVec.ofNat 64 4 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have peerAddress : ptr + 96#64 = state + BitVec.ofNat 64 (offset + 96) := by
    change (state + BitVec.ofNat 64 offset) + BitVec.ofNat 64 96 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have highAddress : ptr + 104#64 = state + BitVec.ofNat 64 (offset + 104) := by
    change (state + BitVec.ofNat 64 offset) + BitVec.ofNat 64 104 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have familyAddress : ptr + 112#64 = state + BitVec.ofNat 64 (offset + 112) := by
    change (state + BitVec.ofNat 64 offset) + BitVec.ofNat 64 112 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have phaseAligned : (ptr + 4#64).toNat % 4 = 0 := by
    rw [phaseAddress]
    exact aligned_at state (offset + 4) 4 (Or.inr (Or.inl rfl)) entry.geometry.alignedState
      (by change (table + index.val * stride + 4) % 4 = 0; omega) (by dsimp [offset]; omega)
  have peerAligned : (ptr + 96#64).toNat % 8 = 0 := by
    rw [peerAddress]
    exact aligned_at state (offset + 96) 8 (Or.inr (Or.inr rfl)) entry.geometry.alignedState
      (by change (table + index.val * stride + 96) % 8 = 0; omega) (by dsimp [offset]; omega)
  have highAligned : (ptr + 104#64).toNat % 8 = 0 := by
    rw [highAddress]
    exact aligned_at state (offset + 104) 8 (Or.inr (Or.inr rfl)) entry.geometry.alignedState
      (by change (table + index.val * stride + 104) % 8 = 0; omega) (by dsimp [offset]; omega)
  have familyAligned : (ptr + 112#64).toNat % 8 = 0 := by
    rw [familyAddress]
    exact aligned_at state (offset + 112) 8 (Or.inr (Or.inr rfl)) entry.geometry.alignedState
      (by change (table + index.val * stride + 112) % 8 = 0; omega) (by dsimp [offset]; omega)
  have hb := phase_step entry sa (show a.mem = s.mem from same) pca pa borrowedPhase phaseAligned
  have readPhase : mappedBytes (p.view a) (ptr + 4#64) 4 = row.phase := by
    rw [phaseAddress]
    simp only [Placement.view, show a.mem = s.mem from same, row, entryAt]
  rw [readPhase] at hb
  have hc := phase_branch entry sb (show b.mem = s.mem from same) pcb wb rb.opened
  have phaseEq : row.phase.setWidth 64 = 1#64 ↔ row.phase = 1#32 := by
    constructor
    · intro eq
      simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] using
        congrArg (fun w : Address => w.setWidth 32) eq
    · intro eq
      rw [eq]
      rfl
  rw [observe_quiet base 8 t (by decide)] at ha
  rw [observe9 base ptr a pa] at hb
  rw [observe_quiet base 10 b (by decide)] at hc
  change ∃ next, Prefix p base stop state query output table count t (checkedTrace base ptr
    (decide (row.phase = 1#32)) (decide (row.peer.lo = key.lo)) (decide (row.peer.hi = key.hi)) (decide (row.peer.family = key.family))) next ∧
    Stable p s next ∧ next.mem = s.mem ∧ LoopRegisters next state cursor remaining key (total + (if qualifies key row then 1 else 0)) ∧
    next.regs.get? .PC = some (sitePC base 18)
  by_cases opened : row.phase = 1#32
  · rw [if_neg (not_not_intro (phaseEq.mpr opened))] at hc
    let c := fallthrough base 10 b
    let d := writeAdvanced base 11 c .x6 row.peer.lo
    have sc : Stable p s c := stable_fallthrough sb
    have sd : Stable p s d := stable_written _ rfl sc
    have rc : LoopRegisters c state cursor remaining key total := rb.fall _ _
    have rd : LoopRegisters d state cursor remaining key total := rc.writeScratch _ _ .x6 (.inr rfl) _
    have pcc := (pc_fallen base 10 b).trans (congrArg some (sequential_eq base 10 11 rfl))
    have pcd := (pc_written base 11 c .x6 row.peer.lo).trans (congrArg some (sequential_eq base 11 12 rfl))
    have ptrC : c.regs.get? .x5 = some ptr := by
      dsimp only [c, b]
      rw [reg_fallen _ _ _ _ (by decide) (by decide),
        read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact pa
    have hd := peer_step entry sc (show c.mem = s.mem from same) pcc ptrC borrowedPeer peerAligned
    have readPeer : mappedBytes (p.view c) (ptr + 96#64) 8 = row.peer.lo := by
      rw [peerAddress]
      simp only [Placement.view, show c.mem = s.mem from same, row, entryAt]
    rw [readPeer] at hd
    have wordPeer : d.regs.get? .x6 = some row.peer.lo := read_written_same _ _ _ _ _ (by decide)
    have he := peer_branch entry sd (show d.mem = s.mem from same) pcd wordPeer rd.peer
    rw [observe11 base ptr c ptrC] at hd
    rw [observe_quiet base 12 d (by decide)] at he
    by_cases lowEq : row.peer.lo = key.lo
    · rw [if_neg (not_not_intro lowEq)] at he
      let e := fallthrough base 12 d
      let f := writeAdvanced base 13 e .x6 row.peer.hi
      have se : Stable p s e := stable_fallthrough sd
      have sf : Stable p s f := stable_written _ rfl se
      have re : LoopRegisters e state cursor remaining key total := rd.fall _ _
      have rf : LoopRegisters f state cursor remaining key total := re.writeScratch _ _ .x6 (.inr rfl) _
      have pce := (pc_fallen base 12 d).trans (congrArg some (sequential_eq base 12 13 rfl))
      have pcf := (pc_written base 13 e .x6 row.peer.hi).trans (congrArg some (sequential_eq base 13 14 rfl))
      have ptrE : e.regs.get? .x5 = some ptr := by
        dsimp only [e, d]
        rw [reg_fallen _ _ _ _ (by decide) (by decide),
          read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
        exact ptrC
      have hf := high_step entry se (show e.mem = s.mem from same) pce ptrE borrowedHigh highAligned
      have readHigh : mappedBytes (p.view e) (ptr + 104#64) 8 = row.peer.hi := by
        rw [highAddress]
        simp only [Placement.view, show e.mem = s.mem from same, row, entryAt]
      rw [readHigh] at hf
      have wordHigh : f.regs.get? .x6 = some row.peer.hi := read_written_same _ _ _ _ _ (by decide)
      have hg := high_branch entry sf (show f.mem = s.mem from same) pcf wordHigh rf.high
      rw [observe13 base ptr e ptrE] at hf
      rw [observe_quiet base 14 f (by decide)] at hg
      by_cases highEq : row.peer.hi = key.hi
      · rw [if_neg (not_not_intro highEq)] at hg
        let g := fallthrough base 14 f
        let h := writeAdvanced base 15 g .x6 row.peer.family
        have sg : Stable p s g := stable_fallthrough sf
        have sh : Stable p s h := stable_written _ rfl sg
        have rg : LoopRegisters g state cursor remaining key total := rf.fall _ _
        have rh : LoopRegisters h state cursor remaining key total := rg.writeScratch _ _ .x6 (.inr rfl) _
        have pcg := (pc_fallen base 14 f).trans (congrArg some (sequential_eq base 14 15 rfl))
        have pch := (pc_written base 15 g .x6 row.peer.family).trans (congrArg some (sequential_eq base 15 16 rfl))
        have ptrG : g.regs.get? .x5 = some ptr := by
          dsimp only [g, f]
          rw [reg_fallen _ _ _ _ (by decide) (by decide),
            read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
          exact ptrE
        have hh := family_step entry sg (show g.mem = s.mem from same) pcg ptrG borrowedFamily familyAligned
        have readFamily : mappedBytes (p.view g) (ptr + 112#64) 8 = row.peer.family := by
          rw [familyAddress]
          simp only [Placement.view, show g.mem = s.mem from same, row, entryAt]
        rw [readFamily] at hh
        have wordFamily : h.regs.get? .x6 = some row.peer.family := read_written_same _ _ _ _ _ (by decide)
        have hi := family_branch entry sh (show h.mem = s.mem from same) pch wordFamily rh.family
        rw [observe15 base ptr g ptrG] at hh
        rw [observe_quiet base 16 h (by decide)] at hi
        by_cases familyEq : row.peer.family = key.family
        · rw [if_neg (not_not_intro familyEq)] at hi
          let i := fallthrough base 16 h
          have si : Stable p s i := stable_fallthrough sh
          have ri : LoopRegisters i state cursor remaining key total := rh.fall _ _
          have pci := (pc_fallen base 16 h).trans (congrArg some (sequential_eq base 16 17 rfl))
          have hj := count_match entry si (show i.mem = s.mem from same) pci ri.totalReg
          rw [observe_quiet base 17 i (by decide)] at hj
          refine ⟨_, ?_, stable_written _ rfl si, same, ?_,
            (pc_written base 17 i .x16 (total + 1)).trans (congrArg some (sequential_eq base 17 18 rfl))⟩
          · simpa [checkedTrace, opened, lowEq, highEq, familyEq] using ha.append (hb.append (hc.append (hd.append (he.append (hf.append (hg.append (hh.append (hi.append hj))))))))
          · simpa [qualifies, opened, lowEq, highEq, familyEq] using ri.increment base 17
        · rw [if_pos familyEq] at hi
          refine ⟨jumpAdvanced base 16 h (sitePC base 18), ?_, stable_jump sh, same, ?_, pc_jumped _ _ _ _⟩
          · simpa [checkedTrace, opened, lowEq, highEq, familyEq] using ha.append (hb.append (hc.append (hd.append (he.append (hf.append (hg.append (hh.append hi)))))))
          · simpa [qualifies, opened, lowEq, highEq, familyEq] using rh.jump base 16 (sitePC base 18)
      · rw [if_pos highEq] at hg
        refine ⟨jumpAdvanced base 14 f (sitePC base 18), ?_, stable_jump sf, same, ?_, pc_jumped _ _ _ _⟩
        · simpa [checkedTrace, opened, lowEq, highEq] using ha.append (hb.append (hc.append (hd.append (he.append (hf.append hg)))))
        · simpa [qualifies, opened, lowEq, highEq] using rf.jump base 14 (sitePC base 18)
    · rw [if_pos lowEq] at he
      refine ⟨jumpAdvanced base 12 d (sitePC base 18), ?_, stable_jump sd, same, ?_, pc_jumped _ _ _ _⟩
      · simpa [checkedTrace, opened, lowEq] using ha.append (hb.append (hc.append (hd.append he)))
      · simpa [qualifies, opened, lowEq] using rd.jump base 12 (sitePC base 18)
  · rw [if_pos (fun eq => opened (phaseEq.mp eq))] at hc
    refine ⟨jumpAdvanced base 10 b (sitePC base 18), ?_, stable_jump sb, same, ?_, pc_jumped _ _ _ _⟩
    · simpa [checkedTrace, opened] using ha.append (hb.append hc)
    · simpa [qualifies, opened] using rb.jump base 10 (sitePC base 18)

end Libp2p.IpCount.RISCV64
