import Proofs.OnDatagramRISCV64Loop

namespace Libp2p.OnDatagram.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def header (p : Placement) (s : Machine) (state : Address) (q : Request) : Machine :=
  let n := store p s (state+16) (BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length)
  let m := store p n (dest state q) (BitVec.ofNat 64 q.length)
  store p m (dest state q + 8) q.kind

theorem reserve {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (ok : Fits q)
    (live : Live p s base t 8) (c : Checked t state query q) (mem : t.mem = s.mem) :
    ∃ u, Prefix p base stop state query q t (headerTrace base state (dest state q)) u ∧
      Live p s base u 14 ∧ Invariant p u state query q 0 ∧ u.mem = (header p s state q).mem := by
  have h8 := op8 b live c.cursor c.pointer
  rw [BitVec.add_comm (BitVec.ofNat 64 q.cursor) state] at h8
  let m8 := t
  let l8 := live
  let m9 := writeAdvanced base 8 m8 .x13 (dest state q)
  have l9 : Live p s base m9 9 := l8.written .x13 _ rfl rfl
  have count9 : m9.regs.get? .x14 = some (BitVec.ofNat 64 q.count) :=
    (read_written_other base 8 t .x14 .x13 _ (by decide) (by decide) (by decide)).trans c.count
  have len9 : m9.regs.get? .x15 = some (BitVec.ofNat 64 q.length) :=
    (read_written_other base 8 t .x15 .x13 _ (by decide) (by decide) (by decide)).trans c.length
  have h9 := op9 b l9 count9 len9
  let count := BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length
  let m10 := writeAdvanced base 9 m9 .x14 (count)
  have l10 : Live p s base m10 10 := l9.written .x14 _ rfl rfl
  have ptr10 : m10.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have val10 : m10.regs.get? .x14 = some (count) := by
    simp (disch := decide) only [m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have h10 := store_prefix b ok .count 10 l10 (word := count) (ptr := state)
    (.Regidx 14) (.Regidx 10) 16 rfl rfl
    (fun u regs => reg10 u _ (prep_read ptr10 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read val10 regs (by decide)))
  rw [observe10 _ _ _ ptr10] at h10
  let m11 := stored 10 base (p.physical (state + 16)) (count) m10
  have l11 : Live p s base m11 11 := l10.stored_next b ok .count _ rfl
  have mem11 := stored_memory (p := p) (t := m10) 10 base (state + 16) (count) (show m10.mem = s.mem from mem)
  have ptr11 : m11.regs.get? .x13 = some (dest state q) := by
    simp (disch := decide) only [m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have val11 : m11.regs.get? .x15 = some (BitVec.ofNat 64 q.length) := by
    simp (disch := decide) only [m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have h11 := store_prefix b ok .size 11 l11 (word := BitVec.ofNat 64 q.length) (ptr := dest state q)
    (.Regidx 15) (.Regidx 13) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg13 u _ (prep_read ptr11 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read val11 regs (by decide)))
  rw [observe11 _ _ _ ptr11] at h11
  let m12 := stored 11 base (p.physical (dest state q)) (BitVec.ofNat 64 q.length) m11
  have l12 : Live p s base m12 12 := l11.stored_next b ok .size _ rfl
  have mem12 := stored_memory (p := p) (t := m11) 11 base (dest state q) (BitVec.ofNat 64 q.length) mem11
  have ptr12 : m12.regs.get? .x13 = some (dest state q) := by
    simp (disch := decide) only [m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have val12 : m12.regs.get? .x16 = some (q.kind) := by
    simp (disch := decide) only [m12, m11, m10, m9, m8,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, stored, patch_regs, c.pointer, c.length, c.kind]
  have h12 := store_prefix b ok .kind 12 l12 (word := q.kind) (ptr := dest state q)
    (.Regidx 16) (.Regidx 13) 8 rfl rfl
    (fun u regs => reg13 u _ (prep_read ptr12 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read val12 regs (by decide)))
  rw [observe12 _ _ _ ptr12] at h12
  let m13 := stored 12 base (p.physical (dest state q + 8)) (q.kind) m12
  have l13 : Live p s base m13 13 := l12.stored_next b ok .kind _ rfl
  have mem13 := stored_memory (p := p) (t := m12) 12 base (dest state q + 8) (q.kind) mem12
  have h13 := constant_prefix b l13.stable l13.image 13 l13.pc (.Regidx 12) .x12 (by decide)
    rfl 16 rfl put12
  rw [observe_quiet _ _ _ (by decide)] at h13
  let m14 := writeAdvanced base 13 m13 .x12 (displacement 0)
  have l14 : Live p s base m14 14 := l13.written .x12 _ rfl rfl
  refine ⟨m14, h8.append (h9.append (h10.append (h11.append (h12.append (h13))))), l14, ?_, mem13⟩
  have src : Payload p s query q := b.payloadWord
  have a := src.storeWord b ok .count count
  have z := (a.storeWord b ok .size (BitVec.ofNat 64 q.length)).storeWord b ok .kind q.kind
  refine ⟨z.transfer mem13, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,stored,patch_regs,
    writeAdvanced,finishAt,prepared,read_put,read_put_other,c.length,c.source]

theorem call {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query stop q)
      s (publicTrace base state query q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some (status q) ∧ final.mem = (expected p s state q).mem := by
  obtain ⟨t, start, live, checked, mem⟩ := setup b
  by_cases ok : Fits q
  · rw [if_pos ok] at live
    obtain ⟨u, head, next, inv, headerMem⟩ := reserve b ok live checked mem
    obtain ⟨final, run, stable, code, exactMem⟩ := copyBody b ok next inv (Nat.zero_add _) headerMem
    refine ⟨final, ?_, stable, by simpa only [status, if_pos ok] using code, ?_⟩
    · simp only [publicTrace, if_pos ok]
      exact start _ _ (head _ _ run)
    · rw [expected, appendRecord, if_pos ok, count_eq ok]
      exact exactMem
  · rw [if_neg ok] at live
    obtain ⟨final, run, stable, code, exactMem⟩ := finish b 23 24 live 1 rfl rfl rfl (by decide) (by decide)
    refine ⟨final, ?_, stable, ?_, ?_⟩
    · simp only [publicTrace, if_neg ok]
      exact start _ _ run
    · rw [status, if_neg ok]
      exact code
    · rw [expected, appendRecord, if_neg ok]
      exact exactMem.trans mem

end Libp2p.OnDatagram.RISCV64
