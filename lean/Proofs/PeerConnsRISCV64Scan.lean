import Proofs.PeerConnsRISCV64Return

namespace Libp2p.PeerConns.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellAddress.RISCV64 (aligned_at)

private theorem sequential_eq (base : Address) (i : Fin 18) (next : Fin 18)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset) :
    sequentialTarget base i = sitePC base next := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem retry_prefix {p : Placement} {s t : Machine}
    {base state query output stop cursor remaining key total : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 12))
    (regs : LoopRegisters t state cursor remaining key total) :
    ∃ next, Prefix p base stop state query output table count t (retryTrace base) next ∧
      Stable p s next ∧ next.mem = s.mem ∧
      next.regs.get? .PC = some (sitePC base 5) ∧
      LoopRegisters next state (cursor + 1680) (remaining - 1) key total := by
  let a := writeAdvanced base 12 t .x13 (cursor + 1680)
  let b := writeAdvanced base 13 a .x14 (remaining - 1)
  let c := jumpAdvanced base 14 b (sitePC base 5)
  have ha := next_cursor entry stable same pc regs.index
  have sa : Stable p s a := stable_written _ rfl stable
  have ra : LoopRegisters a state (cursor + 1680) remaining key total := regs.writeCursor _ _ _
  have pca := (pc_written base 12 t .x13 (cursor + 1680)).trans (congrArg some (sequential_eq base 12 13 rfl))
  have hb := next_count entry sa (show a.mem = s.mem from same) pca ra.count
  have sb : Stable p s b := stable_written _ rfl sa
  have rb : LoopRegisters b state (cursor + 1680) (remaining - 1) key total := ra.writeCount _ _ _
  have pcb := (pc_written base 13 a .x14 (remaining - 1)).trans (congrArg some (sequential_eq base 13 14 rfl))
  have hc := next_jump entry sb (show b.mem = s.mem from same) pcb
  rw [observe_quiet base 12 t (by decide)] at ha
  rw [observe_quiet base 13 a (by decide)] at hb
  rw [observe_quiet base 14 b (by decide)] at hc
  exact ⟨c, ha.append (hb.append hc), stable_jump sb, same, pc_jumped _ _ _ _, rb.jump _ _ _⟩

theorem empty_prefix {p : Placement} {s t : Machine}
    {base state query output stop total : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (remaining : t.regs.get? .x14 = some 0#64)
    (value : t.regs.get? .x16 = some total) :
    ∃ next, Prefix p base stop state query output table count t [event base 5] next ∧
      Stable p s next ∧ next.mem = s.mem ∧
      next.regs.get? .PC = some (sitePC base 15) ∧ next.regs.get? .x16 = some total := by
  have step := count_branch entry stable same pc remaining
  rw [if_pos rfl, observe_quiet base 5 t (by decide)] at step
  exact ⟨_, step, stable_jump stable, same, pc_jumped _ _ _ _,
    (reg_jumped _ _ _ _ _ (by decide) (by decide)).trans value⟩

theorem nonempty_prefix {p : Placement} {s t : Machine}
    {base state query output stop cursor remaining key total : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 5))
    (regs : LoopRegisters t state cursor remaining key total) (present : remaining ≠ 0#64) :
    ∃ next, Prefix p base stop state query output table count t [event base 5] next ∧
      Stable p s next ∧ next.mem = s.mem ∧ LoopRegisters next state cursor remaining key total ∧
      next.regs.get? .PC = some (sitePC base 6) := by
  have step := count_branch entry stable same pc regs.count
  rw [if_neg present, observe_quiet base 5 t (by decide)] at step
  exact ⟨_, step, stable_fallthrough stable, same, regs.fall _ _,
    (pc_fallen base 5 t).trans (congrArg some (sequential_eq base 5 6 rfl))⟩

theorem tested_prefix {p : Placement} {s t : Machine}
    {base state query output stop remaining key total : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 6)) (index : Fin count)
    (regs : LoopRegisters t state (BitVec.ofNat 64 (table + index.val * stride)) remaining key total) :
    let row := entryAt p s state (table + index.val * stride)
    ∃ next, Prefix p base stop state query output table count t (checkedTrace base
      (state + BitVec.ofNat 64 (table + index.val * stride))
      (decide (row.phase = 6#32)) (decide (row.peer = key))) next ∧
      Stable p s next ∧ next.mem = s.mem ∧
      LoopRegisters next state (BitVec.ofNat 64 (table + index.val * stride)) remaining key (total + (if qualifies key row then 1 else 0)) ∧
      next.regs.get? .PC = some (sitePC base 12) := by
  let offset := table + index.val * stride
  let cursor := BitVec.ofNat 64 offset
  let ptr := state + cursor
  let row := entryAt p s state offset
  let a := writeAdvanced base 6 t .x5 ptr
  let b := writeAdvanced base 7 a .x6 (row.phase.setWidth 64)
  have ra : LoopRegisters a state cursor remaining key total := regs.writeScratch _ _ .x5 (.inl rfl) _
  have rb : LoopRegisters b state cursor remaining key total := ra.writeScratch _ _ .x6 (.inr rfl) _
  have sa : Stable p s a := stable_written _ rfl stable
  have sb : Stable p s b := stable_written _ rfl sa
  have ha := address_step entry stable same pc regs.home regs.index
  have pca := (pc_written base 6 t .x5 ptr).trans (congrArg some (sequential_eq base 6 7 rfl))
  have pcb := (pc_written base 7 a .x6 (row.phase.setWidth 64)).trans (congrArg some (sequential_eq base 7 8 rfl))
  have pa : a.regs.get? .x5 = some ptr := read_written_same _ _ _ _ _ (by decide)
  have wb : b.regs.get? .x6 = some (row.phase.setWidth 64) := read_written_same _ _ _ _ _ (by decide)
  have borrowedPhase : Borrowed state query table count (ptr + 4#64) 4 := by
    change Borrowed state query table count (state + BitVec.ofNat 64 offset + BitVec.ofNat 64 4) 4
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .phase index
  have borrowedPeer : Borrowed state query table count (ptr + 16#64) 8 := by
    change Borrowed state query table count (state + BitVec.ofNat 64 offset + BitVec.ofNat 64 16) 8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .peer index
  obtain ⟨_, alignedOffset, _, bounded⟩ := Libp2p.PeerOther.record_bounds entry.geometry index.isLt
  change (table + index.val * stride) % 8 = 0 at alignedOffset
  change state.toNat + (table + index.val * stride + 24) < 2^64 at bounded
  have phaseAddress : ptr + 4#64 = state + BitVec.ofNat 64 (offset + 4) := by
    change (state + BitVec.ofNat 64 offset) + BitVec.ofNat 64 4 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have peerAddress : ptr + 16#64 = state + BitVec.ofNat 64 (offset + 16) := by
    change (state + BitVec.ofNat 64 offset) + BitVec.ofNat 64 16 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have phaseAligned : (ptr + 4#64).toNat % 4 = 0 := by
    rw [phaseAddress]
    exact aligned_at state (offset + 4) 4 (Or.inr (Or.inl rfl)) entry.geometry.alignedState
      (by change (table + index.val * stride + 4) % 4 = 0; omega) (by dsimp [offset]; omega)
  have peerAligned : (ptr + 16#64).toNat % 8 = 0 := by
    rw [peerAddress]
    exact aligned_at state (offset + 16) 8 (Or.inr (Or.inr rfl)) entry.geometry.alignedState
      (by change (table + index.val * stride + 16) % 8 = 0; omega) (by dsimp [offset]; omega)
  have hb := phase_step entry sa (show a.mem = s.mem from same) pca pa borrowedPhase phaseAligned
  have readPhase : mappedBytes (p.view a) (ptr + 4#64) 4 = row.phase := by
    rw [phaseAddress]
    simp only [Placement.view, show a.mem = s.mem from same, row, entryAt]
  rw [readPhase] at hb
  have hc := phase_branch entry sb (show b.mem = s.mem from same) pcb wb rb.opened
  have phaseEq : row.phase.setWidth 64 = 6#64 ↔ row.phase = 6#32 := by
    constructor
    · intro eq
      simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] using
        congrArg (fun w : Address => w.setWidth 32) eq
    · intro eq
      rw [eq]
      rfl
  rw [observe_quiet base 6 t (by decide)] at ha
  rw [observe7 base ptr a pa] at hb
  rw [observe_quiet base 8 b (by decide)] at hc
  change ∃ next, Prefix p base stop state query output table count t (checkedTrace base ptr
    (decide (row.phase = 6#32)) (decide (row.peer = key))) next ∧
    Stable p s next ∧ next.mem = s.mem ∧ LoopRegisters next state cursor remaining key (total + (if qualifies key row then 1 else 0)) ∧
    next.regs.get? .PC = some (sitePC base 12)
  by_cases opened : row.phase = 6#32
  · rw [if_neg (not_not_intro (phaseEq.mpr opened))] at hc
    let c := fallthrough base 8 b
    let d := writeAdvanced base 9 c .x6 row.peer
    have sc : Stable p s c := stable_fallthrough sb
    have sd : Stable p s d := stable_written _ rfl sc
    have rc : LoopRegisters c state cursor remaining key total := rb.fall _ _
    have rd : LoopRegisters d state cursor remaining key total := rc.writeScratch _ _ .x6 (.inr rfl) _
    have pcc := (pc_fallen base 8 b).trans (congrArg some (sequential_eq base 8 9 rfl))
    have pcd := (pc_written base 9 c .x6 row.peer).trans (congrArg some (sequential_eq base 9 10 rfl))
    have ptrC : c.regs.get? .x5 = some ptr := by
      dsimp only [c, b]
      rw [reg_fallen _ _ _ _ (by decide) (by decide),
        read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact pa
    have hd := peer_step entry sc (show c.mem = s.mem from same) pcc ptrC borrowedPeer peerAligned
    have readPeer : mappedBytes (p.view c) (ptr + 16#64) 8 = row.peer := by
      rw [peerAddress]
      simp only [Placement.view, show c.mem = s.mem from same, row, entryAt]
    rw [readPeer] at hd
    have peered : d.regs.get? .x6 = some row.peer := read_written_same _ _ _ _ _ (by decide)
    have he := peer_branch entry sd (show d.mem = s.mem from same) pcd peered rd.peer
    rw [observe9 base ptr c ptrC] at hd
    rw [observe_quiet base 10 d (by decide)] at he
    by_cases matched : row.peer = key
    · rw [if_neg (not_not_intro matched)] at he
      let e := fallthrough base 10 d
      have se : Stable p s e := stable_fallthrough sd
      have re : LoopRegisters e state cursor remaining key total := rd.fall _ _
      have pce := (pc_fallen base 10 d).trans (congrArg some (sequential_eq base 10 11 rfl))
      have hf := count_match entry se (show e.mem = s.mem from same) pce re.totalReg
      rw [observe_quiet base 11 e (by decide)] at hf
      refine ⟨_, ?_, stable_written _ rfl se, same, ?_,
        (pc_written base 11 e .x16 (total + 1)).trans (congrArg some (sequential_eq base 11 12 rfl))⟩
      · simpa [checkedTrace, opened, matched] using ha.append (hb.append (hc.append (hd.append (he.append hf))))
      · simpa [qualifies, opened, matched] using re.increment base 11
    · rw [if_pos matched] at he
      refine ⟨jumpAdvanced base 10 d (sitePC base 12), ?_, stable_jump sd, same, ?_, pc_jumped _ _ _ _⟩
      · simpa [checkedTrace, opened, matched] using ha.append (hb.append (hc.append (hd.append he)))
      · simpa [qualifies, opened, matched] using rd.jump base 10 (sitePC base 12)
  · rw [if_pos (fun eq => opened (phaseEq.mp eq))] at hc
    refine ⟨jumpAdvanced base 8 b (sitePC base 12), ?_, stable_jump sb, same, ?_, pc_jumped _ _ _ _⟩
    · simpa [checkedTrace, opened] using ha.append (hb.append hc)
    · simpa [qualifies, opened] using rb.jump base 8 (sitePC base 12)

end Libp2p.PeerConns.RISCV64
