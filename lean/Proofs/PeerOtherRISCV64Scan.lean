import Proofs.PeerOtherRISCV64Return

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellAddress.RISCV64 (aligned_at)

private theorem sequential_eq (base : Address) (i : Fin 20) (next : Fin 20)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset) :
    sequentialTarget base i = sitePC base next := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem retry_prefix {p : Placement} {s t : Machine}
    {base state query output stop cursor remaining key excluded : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 13))
    (regs : LoopRegisters t state cursor remaining key excluded) :
    ∃ next trace, Prefix base stop t trace next ∧ trace.length = 3 ∧
      Stable p s next ∧ next.mem = s.mem ∧
      next.regs.get? .PC = some (sitePC base 5) ∧
      LoopRegisters next state (cursor + 1680) (remaining - 1) key excluded := by
  let a := writeAdvanced base 13 t .x13 (cursor + 1680)
  let b := writeAdvanced base 14 a .x14 (remaining - 1)
  let c := jumpAdvanced base 15 b (sitePC base 5)
  have ha := next_cursor entry stable same pc regs.index
  have sa : Stable p s a := stable_written _ rfl stable
  have ra : LoopRegisters a state (cursor + 1680) remaining key excluded := regs.writeCursor _ _ _
  have pca := (pc_written base 13 t .x13 (cursor + 1680)).trans (congrArg some (sequential_eq base 13 14 rfl))
  have hb := next_count entry sa (show a.mem = s.mem from same) pca ra.count
  have sb : Stable p s b := stable_written _ rfl sa
  have rb : LoopRegisters b state (cursor + 1680) (remaining - 1) key excluded := ra.writeCount _ _ _
  have pcb := (pc_written base 14 a .x14 (remaining - 1)).trans (congrArg some (sequential_eq base 14 15 rfl))
  have hc := next_jump entry sb (show b.mem = s.mem from same) pcb
  exact ⟨c, _, ha.append (hb.append hc), rfl, stable_jump sb, same, pc_jumped _ _ _ _, rb.jump _ _ _⟩

theorem empty_prefix {p : Placement} {s t : Machine}
    {base state query output stop : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (remaining : t.regs.get? .x14 = some 0#64) :
    ∃ next trace, Prefix base stop t trace next ∧ trace.length = 2 ∧
      Stable p s next ∧ next.mem = s.mem ∧
      next.regs.get? .PC = some (sitePC base 17) ∧ next.regs.get? .x13 = some 0#64 := by
  let a := jumpAdvanced base 5 t (sitePC base 16)
  let b := writeAdvanced base 16 a .x13 0#64
  have sa : Stable p s a := stable_jump stable
  have step := count_branch entry stable same pc remaining
  rw [if_pos rfl] at step
  have result := absent_step entry sa (show a.mem = s.mem from same) (pc_jumped base 5 t _)
  exact ⟨b, _, step.append result, rfl, stable_written _ rfl sa, same,
    (pc_written base 16 a .x13 0#64).trans (congrArg some (sequential_eq base 16 17 rfl)),
    read_written_same _ _ _ _ _ (by decide)⟩

theorem nonempty_prefix {p : Placement} {s t : Machine}
    {base state query output stop cursor remaining key excluded : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 5))
    (regs : LoopRegisters t state cursor remaining key excluded) (present : remaining ≠ 0#64) :
    ∃ next trace, Prefix base stop t trace next ∧ trace.length = 2 ∧
      Stable p s next ∧ next.mem = s.mem ∧ LoopRegisters next state cursor remaining key excluded ∧
      next.regs.get? .PC = some (sitePC base (if cursor = excluded then 13 else 7)) := by
  let a := fallthrough base 5 t
  have sa : Stable p s a := stable_fallthrough stable
  have first := count_branch entry stable same pc regs.count
  rw [if_neg present] at first
  have ra : LoopRegisters a state cursor remaining key excluded := regs.fall _ _
  have pca := (pc_fallen base 5 t).trans (congrArg some (sequential_eq base 5 6 rfl))
  have second := exclude_branch entry sa (show a.mem = s.mem from same) pca ra.index ra.exclude
  by_cases skip : cursor = excluded
  · rw [if_pos skip] at second ⊢
    exact ⟨_, _, first.append second, rfl, stable_jump sa, same, ra.jump _ _ _, pc_jumped _ _ _ _⟩
  · rw [if_neg skip] at second ⊢
    exact ⟨_, _, first.append second, rfl, stable_fallthrough sa, same, ra.fall _ _,
      (pc_fallen base 6 a).trans (congrArg some (sequential_eq base 6 7 rfl))⟩

theorem tested_prefix {p : Placement} {s t : Machine}
    {base state query output stop remaining key excluded : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 7)) (index : Fin count)
    (regs : LoopRegisters t state (BitVec.ofNat 64 (table + index.val * stride)) remaining key excluded) :
    let row := entryAt p s state (table + index.val * stride)
    let eligibleRow := row.phase = 6#32 ∧ row.peer = key
    ∃ next trace, Prefix base stop t trace next ∧ trace.length ≤ 6 ∧
      Stable p s next ∧ next.mem = s.mem ∧
      LoopRegisters next state (BitVec.ofNat 64 (table + index.val * stride)) remaining key excluded ∧
      next.regs.get? .PC = some (sitePC base (if eligibleRow then 17 else 13)) := by
  let offset := table + index.val * stride
  let cursor := BitVec.ofNat 64 offset
  let ptr := state + cursor
  let row := entryAt p s state offset
  let a := writeAdvanced base 7 t .x5 ptr
  let b := writeAdvanced base 8 a .x6 (row.phase.setWidth 64)
  have ra : LoopRegisters a state cursor remaining key excluded := regs.writeScratch _ _ .x5 (.inl rfl) _
  have rb : LoopRegisters b state cursor remaining key excluded := ra.writeScratch _ _ .x6 (.inr rfl) _
  have sa : Stable p s a := stable_written _ rfl stable
  have sb : Stable p s b := stable_written _ rfl sa
  have ha := address_step entry stable same pc regs.home regs.index
  have pca := (pc_written base 7 t .x5 ptr).trans (congrArg some (sequential_eq base 7 8 rfl))
  have pcb := (pc_written base 8 a .x6 (row.phase.setWidth 64)).trans (congrArg some (sequential_eq base 8 9 rfl))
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
  obtain ⟨_, alignedOffset, _, bounded⟩ := record_bounds entry.geometry index.isLt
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
  change ∃ next trace, Prefix base stop t trace next ∧ trace.length ≤ 6 ∧
    Stable p s next ∧ next.mem = s.mem ∧ LoopRegisters next state cursor remaining key excluded ∧
    next.regs.get? .PC = some (sitePC base (if row.phase = 6#32 ∧ row.peer = key then 17 else 13))
  by_cases opened : row.phase = 6#32
  · rw [if_neg (not_not_intro (phaseEq.mpr opened))] at hc
    let c := fallthrough base 9 b
    let d := writeAdvanced base 10 c .x6 row.peer
    have sc : Stable p s c := stable_fallthrough sb
    have sd : Stable p s d := stable_written _ rfl sc
    have rc : LoopRegisters c state cursor remaining key excluded := rb.fall _ _
    have rd : LoopRegisters d state cursor remaining key excluded := rc.writeScratch _ _ .x6 (.inr rfl) _
    have pcc := (pc_fallen base 9 b).trans (congrArg some (sequential_eq base 9 10 rfl))
    have pcd := (pc_written base 10 c .x6 row.peer).trans (congrArg some (sequential_eq base 10 11 rfl))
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
    by_cases matched : row.peer = key
    · rw [if_neg (not_not_intro matched)] at he
      rw [if_pos ⟨opened, matched⟩]
      let e := fallthrough base 11 d
      have se : Stable p s e := stable_fallthrough sd
      have re : LoopRegisters e state cursor remaining key excluded := rd.fall _ _
      have pce := (pc_fallen base 11 d).trans (congrArg some (sequential_eq base 11 12 rfl))
      have hf := match_jump entry se (show e.mem = s.mem from same) pce
      exact ⟨_, _, ha.append (hb.append (hc.append (hd.append (he.append hf)))), by simp,
        stable_jump se, same, re.jump _ _ _, pc_jumped _ _ _ _⟩
    · rw [if_pos matched] at he
      rw [if_neg (fun h => matched h.2)]
      exact ⟨_, _, ha.append (hb.append (hc.append (hd.append he))), by simp, stable_jump sd, same,
        rd.jump _ _ _, pc_jumped _ _ _ _⟩
  · rw [if_pos (fun eq => opened (phaseEq.mp eq))] at hc
    rw [if_neg (fun h => opened h.1)]
    exact ⟨_, _, ha.append (hb.append hc), by simp, stable_jump sb, same, rb.jump _ _ _, pc_jumped _ _ _ _⟩

end Libp2p.PeerOther.RISCV64
