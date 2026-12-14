import Proofs.ConnPendingRISCV64Setup
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.ConnPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)


theorem inspectCredit {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} (b : Boundary p s base state query out stop q)
    (inv : Candidate s t state query out q e) (pos : Live p s base t 19)
    (inside : e ∈ q.chain) (data : mappedBytes (p.view s) (record state q e + 80#64) 8 = e.recv) :
    ∃ u, Prefix p base stop state query out q t ((pieces base query).credit (record state q e)) u ∧
      Candidate s u state query out q e ∧
      (if e.credit ≠ 0#64 then Live p s base u 32 else Live p s base u 22) := by
  let m19 := t
  have l19 : Live p s base m19 19 := pos
  have ptr19 : m19.regs.get? .x7 = some (record state q e) := by
    simp (disch := decide) only [m19,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h19 := field_prefix b l19.stable l19.image 19 l19.pc
    (ptr := record state q e) (address := record state q e + 80#64) (.Regidx 28) (.Regidx 7) 80 rfl rfl
    (loan := Borrowed.stream e inside 80 (by decide)) (recordAligned b inside 80 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read ptr19 regs (by decide))) .x28 rfl (by decide) put28
  have value19 : mappedBytes (p.view m19) (record state q e + 80#64) 8 = e.recv := by
    have mem : m19.mem = s.mem := inv.mem
    simpa only [Placement.view,mem] using data
  rw [value19, observe19 _ _ _ ptr19] at h19
  let m20 := writeAdvanced base 19 m19 .x28 (e.recv)
  have l20 : Live p s base m20 20 := l19.written .x28 _ rfl rfl
  have left20 : m20.regs.get? .x28 = some (e.recv) := by
    simp (disch := decide) only [m20,m19,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h20 := op20 b l20 left20
  let m21 := writeAdvanced base 20 m20 .x29 (e.recv >>> (16 : Nat))
  have l21 : Live p s base m21 21 := l20.written .x29 _ rfl rfl
  have testValue : m21.regs.get? .x29 = some (e.recv >>> (16 : Nat)) := by
    simp (disch := decide) only [m21,m20,m19,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h21 := test21 b l21 testValue
  have cs : e.recv >>> (16 : Nat) ≠ 0#64 ↔ e.credit ≠ 0#64 := credit_shift e
  simp only [cs] at h21
  have pre := h19.append (h20.append (h21))
  by_cases test : e.credit ≠ 0#64
  · rw [if_pos test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_pos test]; exact l21.jumped
    all_goals simp (disch := decide) only [m21,m20,m19,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  · rw [if_neg test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_neg test]; exact l21.fallen rfl
    all_goals simp (disch := decide) only [m21,m20,m19,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]

theorem inspectQueue {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} (b : Boundary p s base state query out stop q)
    (inv : Candidate s t state query out q e) (pos : Live p s base t 22)
    (inside : e ∈ q.chain) (data : mappedBytes (p.view s) (record state q e + 88#64) 8 = e.queue) :
    ∃ u, Prefix p base stop state query out q t ((pieces base query).queue (record state q e)) u ∧
      Candidate s u state query out q e ∧
      (if e.queue = sentinel then Live p s base u 29 else Live p s base u 24) := by
  let m22 := t
  have l22 : Live p s base m22 22 := pos
  have ptr22 : m22.regs.get? .x7 = some (record state q e) := by
    simp (disch := decide) only [m22,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h22 := field_prefix b l22.stable l22.image 22 l22.pc
    (ptr := record state q e) (address := record state q e + 88#64) (.Regidx 28) (.Regidx 7) 88 rfl rfl
    (loan := Borrowed.stream e inside 88 (by decide)) (recordAligned b inside 88 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read ptr22 regs (by decide))) .x28 rfl (by decide) put28
  have value22 : mappedBytes (p.view m22) (record state q e + 88#64) 8 = e.queue := by
    have mem : m22.mem = s.mem := inv.mem
    simpa only [Placement.view,mem] using data
  rw [value22, observe22 _ _ _ ptr22] at h22
  let m23 := writeAdvanced base 22 m22 .x28 (e.queue)
  have l23 : Live p s base m23 23 := l22.written .x28 _ rfl rfl
  have testValue : m23.regs.get? .x28 = some (e.queue) := by
    simp (disch := decide) only [m23,m22,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have compareValue : m23.regs.get? .x5 = some (sentinel) := by
    simp (disch := decide) only [m23,m22,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h23 := test23 b l23 testValue compareValue
  have pre := h22.append (h23)
  by_cases test : e.queue = sentinel
  · rw [if_pos test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_pos test]; exact l23.jumped
    all_goals simp (disch := decide) only [m23,m22,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  · rw [if_neg test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_neg test]; exact l23.fallen rfl
    all_goals simp (disch := decide) only [m23,m22,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]

theorem inspectMux {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} (b : Boundary p s base state query out stop q)
    (inv : Candidate s t state query out q e) (pos : Live p s base t 24) :
    ∃ u, Prefix p base stop state query out q t ((pieces base query).mux) u ∧
      Candidate s u state query out q e ∧
      (if q.yamux = 0#64 then Live p s base u 32 else Live p s base u 27) := by
  let m24 := t
  have l24 : Live p s base m24 24 := pos
  have querySpan : query.toNat + 1640 ≤ 2^64 := b.queryExtent
  have ptr24 : m24.regs.get? .x11 = some (query) := by
    simp (disch := decide) only [m24,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h24 := field_prefix b l24.stable l24.image 24 l24.pc
    (ptr := query) (address := query + 8#64) (.Regidx 28) (.Regidx 11) 8 rfl rfl
    (loan := Borrowed.flags) (aligned_at query 8 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide) (by omega))
    (fun u regs => reg11 u _ (prep_read ptr24 regs (by decide))) .x28 rfl (by decide) put28
  have value24 : mappedBytes (p.view m24) (query + 8#64) 8 = q.flags := by
    have mem : m24.mem = s.mem := inv.mem
    simpa only [Placement.view,mem] using b.data.2.2.2.2.2.1
  rw [value24, observe24 _ _ _ ptr24] at h24
  let m25 := writeAdvanced base 24 m24 .x28 (q.flags)
  have l25 : Live p s base m25 25 := l24.written .x28 _ rfl rfl
  have left25 : m25.regs.get? .x28 = some (q.flags) := by
    simp (disch := decide) only [m25,m24,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h25 := op25 b l25 left25
  let m26 := writeAdvanced base 25 m25 .x29 (q.yamux)
  have l26 : Live p s base m26 26 := l25.written .x29 _ rfl rfl
  have testValue : m26.regs.get? .x29 = some (q.yamux) := by
    simp (disch := decide) only [m26,m25,m24,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h26 := test26 b l26 testValue
  have pre := h24.append (h25.append (h26))
  by_cases test : q.yamux = 0#64
  · rw [if_pos test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_pos test]; exact l26.jumped
    all_goals simp (disch := decide) only [m26,m25,m24,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  · rw [if_neg test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_neg test]; exact l26.fallen rfl
    all_goals simp (disch := decide) only [m26,m25,m24,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]

theorem inspectWindow {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} (b : Boundary p s base state query out stop q)
    (inv : Candidate s t state query out q e) (pos : Live p s base t 27)
    (inside : e ∈ q.chain) (data : mappedBytes (p.view s) (record state q e + 64#64) 8 = e.window) :
    ∃ u, Prefix p base stop state query out q t ((pieces base query).window (record state q e)) u ∧
      Candidate s u state query out q e ∧
      (if e.window ≠ 0#64 then Live p s base u 32 else Live p s base u 29) := by
  let m27 := t
  have l27 : Live p s base m27 27 := pos
  have ptr27 : m27.regs.get? .x7 = some (record state q e) := by
    simp (disch := decide) only [m27,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h27 := field_prefix b l27.stable l27.image 27 l27.pc
    (ptr := record state q e) (address := record state q e + 64#64) (.Regidx 28) (.Regidx 7) 64 rfl rfl
    (loan := Borrowed.stream e inside 64 (by decide)) (recordAligned b inside 64 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read ptr27 regs (by decide))) .x28 rfl (by decide) put28
  have value27 : mappedBytes (p.view m27) (record state q e + 64#64) 8 = e.window := by
    have mem : m27.mem = s.mem := inv.mem
    simpa only [Placement.view,mem] using data
  rw [value27, observe27 _ _ _ ptr27] at h27
  let m28 := writeAdvanced base 27 m27 .x28 (e.window)
  have l28 : Live p s base m28 28 := l27.written .x28 _ rfl rfl
  have testValue : m28.regs.get? .x28 = some (e.window) := by
    simp (disch := decide) only [m28,m27,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h28 := test28 b l28 testValue
  have pre := h27.append (h28)
  by_cases test : e.window ≠ 0#64
  · rw [if_pos test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_pos test]; exact l28.jumped
    all_goals simp (disch := decide) only [m28,m27,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  · rw [if_neg test] at pre
    refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals try first | rw [if_neg test]; exact l28.fallen rfl
    all_goals simp (disch := decide) only [m28,m27,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]

theorem advance {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} {es : List Entry} (b : Boundary p s base state query out stop q)
    (inv : Candidate s t state query out q e) (pos : Live p s base t 29)
    (inside : e ∈ q.chain) (data : mappedBytes (p.view s) (record state q e + 112#64) 8 = headIndex es) :
    ∃ u, Prefix p base stop state query out q t ((pieces base query).advance (record state q e)) u ∧
      Scanning s u state query out q ∧
      u.regs.get? .x14 = some (headIndex es) ∧ Live p s base u 10 := by
  let m29 := t
  have l29 : Live p s base m29 29 := pos
  have ptr29 : m29.regs.get? .x7 = some (record state q e) := by
    simp (disch := decide) only [m29,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]
  have h29 := field_prefix b l29.stable l29.image 29 l29.pc
    (ptr := record state q e) (address := record state q e + 112#64) (.Regidx 14) (.Regidx 7) 112 rfl rfl
    (loan := Borrowed.stream e inside 112 (by decide)) (recordAligned b inside 112 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read ptr29 regs (by decide))) .x14 rfl (by decide) put14
  have value29 : mappedBytes (p.view m29) (record state q e + 112#64) 8 = headIndex es := by
    have mem : m29.mem = s.mem := inv.mem
    simpa only [Placement.view,mem] using data
  rw [value29, observe29 _ _ _ ptr29] at h29
  let m30 := writeAdvanced base 29 m29 .x14 (headIndex es)
  have l30 : Live p s base m30 30 := l29.written .x14 _ rfl rfl
  have h30 := back b l30
  have pre := h29.append (h30)
  refine ⟨_,pre,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,l30.jumped⟩
  all_goals simp (disch := decide) only [m30,m29,fallthrough,jumpAdvanced,writeAdvanced,finishAt,prepared,read_put,read_put_other,
      inv.stateAt,inv.queryAt,inv.outAt,inv.table,inv.one,inv.stride,inv.none,inv.fin,inv.slot]

end Libp2p.ConnPending.RISCV64
