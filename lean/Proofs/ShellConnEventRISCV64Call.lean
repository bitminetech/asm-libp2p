import Proofs.ShellConnEventRISCV64Return

namespace Libp2p.ShellConnEvent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

theorem reserve {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (ok : Fits q)
    (live : Live p s base t 8) (c : Checked t state query q) (mem : t.mem = s.mem) :
    ∃ f, ClosedExecution base stop (PeerSafe p base state query stop q) t
        (successTrace base state query (dest state q)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧ f.mem = (expected p s state q).mem := by
  let m8 := t
  let l8 := live
  have ptr8 := c.request
  let m9 := writeAdvanced base 8 m8 .x12 (q.handle)
  have l9 : Live p s base m9 9 := l8.written .x12 _ rfl rfl
  have h8 := field_prefix b l8.stable l8.image 8 l8.pc
    (ptr := query) (address := query + 8#64) (.Regidx 12) (.Regidx 11) 8 rfl rfl
    (loan := Borrowed.handle) (aligned_at query 8 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide)
      (by have span : query.toNat + 24 ≤ 2^64 := b.queryExtent; omega))
    (fun u regs => reg11 u _ (prep_read ptr8 regs (by decide))) .x12 rfl (by decide) put12
  have field8 : mappedBytes (p.view m8) (query + 8#64) 8 = q.handle := by
    have same : m8.mem = s.mem := mem
    simpa only [mappedBytes, Placement.view, same] using b.handleWord
  rw [field8, observe8 _ _ _ ptr8] at h8
  have ptr9 : m9.regs.get? .x11 = some query :=
    (read_written_other base 8 t .x11 .x12 _ (by decide) (by decide) (by decide)).trans c.request
  let m10 := writeAdvanced base 9 m9 .x11 (q.value)
  have l10 : Live p s base m10 10 := l9.written .x11 _ rfl rfl
  have h9 := field_prefix b l9.stable l9.image 9 l9.pc
    (ptr := query) (address := query + 16#64) (.Regidx 11) (.Regidx 11) 16 rfl rfl
    (loan := Borrowed.value) (aligned_at query 16 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide)
      (by have span : query.toNat + 24 ≤ 2^64 := b.queryExtent; omega))
    (fun u regs => reg11 u _ (prep_read ptr9 regs (by decide))) .x11 rfl (by decide) put11
  have field9 : mappedBytes (p.view m9) (query + 16#64) 8 = q.value := by
    have same : m9.mem = s.mem := mem
    simpa only [mappedBytes, Placement.view, same] using b.valueWord
  rw [field9, observe9 _ _ _ ptr9] at h9
  have offset10 : m10.regs.get? .x13 = some (BitVec.ofNat 64 q.cursor) := by
    simp (disch := decide) only [m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, c.cursor]
  have state10 : m10.regs.get? .x10 = some state := by
    simp (disch := decide) only [m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, c.pointer]
  have h10 := op10 b l10 offset10 state10
  rw [BitVec.add_comm (BitVec.ofNat 64 q.cursor) state] at h10
  let m11 := writeAdvanced base 10 m10 .x13 (dest state q)
  have l11 : Live p s base m11 11 := l10.written .x13 _ rfl rfl
  have count11 : m11.regs.get? .x14 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, c.count]
  have len11 : m11.regs.get? .x15 = some (BitVec.ofNat 64 q.length) := by
    simp (disch := decide) only [m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, c.length]
  have h11 := op11 b l11 count11 len11
  let count := BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length
  let m12 := writeAdvanced base 11 m11 .x14 (count)
  have l12 : Live p s base m12 12 := l11.written .x14 _ rfl rfl
  have ptr12 : m12.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have val12 : m12.regs.get? .x14 = some (count) := by
    simp (disch := decide) only [m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have h12 := store_prefix b ok .count 12 l12 (word := count) (ptr := state)
    (.Regidx 14) (.Regidx 10) 16 rfl rfl
    (fun u regs => reg10 u _ (prep_read ptr12 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read val12 regs (by decide)))
  rw [observe12 _ _ _ ptr12] at h12
  let m13 := stored 12 base (p.physical (state + 16)) (count) m12
  have l13 : Live p s base m13 13 := l12.stored_next b ok .count _ rfl
  have mem13 := stored_memory (p := p) (t := m12) 12 base (state + 16) (count) (show m12.mem = s.mem from mem)
  have ptr13 : m13.regs.get? .x13 = some (dest state q) := by
    simp (disch := decide) only [m13, m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have val13 : m13.regs.get? .x15 = some (BitVec.ofNat 64 q.length) := by
    simp (disch := decide) only [m13, m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have h13 := store_prefix b ok .size 13 l13 (word := BitVec.ofNat 64 q.length) (ptr := dest state q)
    (.Regidx 15) (.Regidx 13) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg13 u _ (prep_read ptr13 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val13 regs (by decide)))
  rw [observe13 _ _ _ ptr13] at h13
  let m14 := stored 13 base (p.physical (dest state q)) (BitVec.ofNat 64 q.length) m13
  have l14 : Live p s base m14 14 := l13.stored_next b ok .size _ rfl
  have mem14 := stored_memory (p := p) (t := m13) 13 base (dest state q) (BitVec.ofNat 64 q.length) mem13
  have ptr14 : m14.regs.get? .x13 = some (dest state q) := by
    simp (disch := decide) only [m14, m13, m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have val14 : m14.regs.get? .x16 = some (q.kind) := by
    simp (disch := decide) only [m14, m13, m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have h14 := store_prefix b ok .kind 14 l14 (word := q.kind) (ptr := dest state q)
    (.Regidx 16) (.Regidx 13) 8 rfl rfl
    (fun u regs => reg13 u _ (prep_read ptr14 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read val14 regs (by decide)))
  rw [observe14 _ _ _ ptr14] at h14
  let m15 := stored 14 base (p.physical (dest state q + 8)) (q.kind) m14
  have l15 : Live p s base m15 15 := l14.stored_next b ok .kind _ rfl
  have mem15 := stored_memory (p := p) (t := m14) 14 base (dest state q + 8) (q.kind) mem14
  have ptr15 : m15.regs.get? .x13 = some (dest state q) := by
    simp (disch := decide) only [m15, m14, m13, m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have val15 : m15.regs.get? .x12 = some (q.handle) := by
    simp (disch := decide) only [m15, m14, m13, m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have h15 := store_prefix b ok .handle 15 l15 (word := q.handle) (ptr := dest state q)
    (.Regidx 12) (.Regidx 13) 16 rfl rfl
    (fun u regs => reg13 u _ (prep_read ptr15 regs (by decide)))
    (fun u regs => reg12 u _ (prep_read val15 regs (by decide)))
  rw [observe15 _ _ _ ptr15] at h15
  let m16 := stored 15 base (p.physical (dest state q + 16)) (q.handle) m15
  have l16 : Live p s base m16 16 := l15.stored_next b ok .handle _ rfl
  have mem16 := stored_memory (p := p) (t := m15) 15 base (dest state q + 16) (q.handle) mem15
  have ptr16 : m16.regs.get? .x13 = some (dest state q) := by
    simp (disch := decide) only [m16, m15, m14, m13, m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have val16 : m16.regs.get? .x11 = some (q.value) := by
    simp (disch := decide) only [m16, m15, m14, m13, m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have h16 := store_prefix b ok .value 16 l16 (word := q.value) (ptr := dest state q)
    (.Regidx 11) (.Regidx 13) 24 rfl rfl
    (fun u regs => reg13 u _ (prep_read ptr16 regs (by decide)))
    (fun u regs => reg11 u _ (prep_read val16 regs (by decide)))
  rw [observe16 _ _ _ ptr16] at h16
  let m17 := stored 16 base (p.physical (dest state q + 24)) (q.value) m16
  have l17 : Live p s base m17 17 := l16.stored_next b ok .value _ rfl
  have mem17 := stored_memory (p := p) (t := m16) 16 base (dest state q + 24) (q.value) mem16
  obtain ⟨f, run, stable, status, finalMem⟩ := finish b 17 18 l17 0 rfl rfl rfl (by decide) (by decide)
  have path := h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14.append (h15.append (h16))))))))
  refine ⟨f, path _ _ run, stable, status, ?_⟩
  rw [expected, appendRecord, if_pos ok, count_eq ok]
  exact finalMem.trans mem17

theorem call {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query stop q)
      s (publicTrace base state query q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some (status q) ∧ final.mem = (expected p s state q).mem := by
  obtain ⟨t, start, live, checked, mem⟩ := setup b
  by_cases ok : Fits q
  · rw [if_pos ok] at live
    obtain ⟨final, run, stable, code, exactMem⟩ := reserve b ok live checked mem
    refine ⟨final, ?_, stable, by simpa only [status, if_pos ok] using code, exactMem⟩
    simp only [publicTrace, if_pos ok]
    exact start _ _ run
  · rw [if_neg ok] at live
    obtain ⟨final, run, stable, code, exactMem⟩ := finish b 19 20 live 1 rfl rfl rfl (by decide) (by decide)
    refine ⟨final, ?_, stable, ?_, ?_⟩
    · simp only [publicTrace, if_neg ok]
      exact start _ _ run
    · rw [status, if_neg ok]
      exact code
    · rw [expected, appendRecord, if_neg ok]
      exact exactMem.trans mem

end Libp2p.ShellConnEvent.RISCV64
