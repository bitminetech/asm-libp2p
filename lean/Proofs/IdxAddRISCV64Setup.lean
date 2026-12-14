import Proofs.IdxAddRISCV64Observations
import Proofs.IdxAddRISCV64Scalar

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Libp2p.ShellRoom.RISCV64 (borrow)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

structure Partial (t : Machine) (state : Address) (q : Request) (x : Address) (r n : Nat) : Prop where
  index : t.regs.get? .x10 = some state
  slots : t.regs.get? .x11 = some (BitVec.ofNat 64 q.slots)
  entry : t.regs.get? .x12 = some (BitVec.ofNat 64 q.entry)
  hash : t.regs.get? .x13 = some x
  rem : t.regs.get? .x14 = some (BitVec.ofNat 64 r)
  remaining : t.regs.get? .x15 = some (BitVec.ofNat 64 n)

theorem setup {p : Placement} {s : Machine} {base state query output stop : Address}
    {q : Request} {cells : Cells} (b : Boundary p s base state query output stop q.slots)
    (inputs : Inputs p s state query q cells) :
    ∃ t, Prefix p base stop state query output q.slots s (setupTrace base query) t ∧
      Live p s base t 5 ∧ Partial t state q q.hash 0 64 := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, rfl, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  have q0 := b.queryPointer
  let m1 := writeAdvanced base 0 m0 .x13 (q.hash)
  have l1 : Live p s base m1 1 := l0.written .x13 _ rfl rfl
  have h0 := field_prefix b l0.stable (l0.image b.image) 0 l0.pc
    (ptr := query) (address := query + 8#64) (.Regidx 13) (.Regidx 11) 8 rfl rfl
    (loan := Borrowed.hash) (aligned_at query 8 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide)
      (by have bound : query.toNat + 24 ≤ 2^64 := b.queryExtent; omega))
    (fun u regs => reg11 u _ (prep_read q0 regs (by decide))) .x13 rfl (by decide) put13
  have value0 : mappedBytes (p.view m0) (query + 8#64) 8 = q.hash := inputs.hash
  rw [value0] at h0
  have q1 : m1.regs.get? .x11 = some query :=
    (read_written_other base 0 m0 .x11 .x13 _ (by decide) (by decide) (by decide)).trans q0
  let m2 := writeAdvanced base 1 m1 .x12 (BitVec.ofNat 64 q.entry)
  have l2 : Live p s base m2 2 := l1.written .x12 _ rfl rfl
  have h1 := field_prefix b l1.stable (l1.image b.image) 1 l1.pc
    (ptr := query) (address := query + 16#64) (.Regidx 12) (.Regidx 11) 16 rfl rfl
    (loan := Borrowed.entry) (aligned_at query 16 8 (Or.inr (Or.inr rfl)) b.queryAligned (by decide)
      (by have bound : query.toNat + 24 ≤ 2^64 := b.queryExtent; omega))
    (fun u regs => reg11 u _ (prep_read q1 regs (by decide))) .x12 rfl (by decide) put12
  have value1 : mappedBytes (p.view m1) (query + 16#64) 8 = BitVec.ofNat 64 q.entry := inputs.entry
  rw [value1] at h1
  have q2 : m2.regs.get? .x11 = some query :=
    (read_written_other base 1 m1 .x11 .x12 _ (by decide) (by decide) (by decide)).trans q1
  let m3 := writeAdvanced base 2 m2 .x11 (BitVec.ofNat 64 q.slots)
  have l3 : Live p s base m3 3 := l2.written .x11 _ rfl rfl
  have h2 := field_prefix b l2.stable (l2.image b.image) 2 l2.pc
    (ptr := query) (address := query) (.Regidx 11) (.Regidx 11) 0 rfl (by change query + 0#64 = query; exact BitVec.add_zero _)
    (loan := Borrowed.slots) b.queryAligned
    (fun u regs => reg11 u _ (prep_read q2 regs (by decide))) .x11 rfl (by decide) put11
  have value2 : mappedBytes (p.view m2) query 8 = BitVec.ofNat 64 q.slots := b.countHeader
  rw [value2] at h2
  let m4 := writeAdvanced base 3 m3 .x14 (0#64)
  have l4 : Live p s base m4 4 := l3.written .x14 _ rfl rfl
  have h3 := constant_prefix b l3.stable (l3.image b.image) 3 l3.pc
    (.Regidx 14) .x14 (by decide) rfl 0 rfl put14
  let m5 := writeAdvanced base 4 m4 .x15 (64#64)
  have l5 : Live p s base m5 5 := l4.written .x15 _ rfl rfl
  have h4 := constant_prefix b l4.stable (l4.image b.image) 4 l4.pc
    (.Regidx 15) .x15 (by decide) rfl 64 rfl put15
  have path : Prefix p base stop state query output q.slots m0
      [siteObservation base 0 m0, siteObservation base 1 m1, siteObservation base 2 m2, siteObservation base 3 m3, siteObservation base 4 m4] m5 :=
    h0.append (h1.append (h2.append (h3.append (h4))))
  rw [observe0 _ _ _ q0, observe1 _ _ _ q1, observe2 _ _ _ q2, observe_quiet _ 3 _ (by decide),
    observe_quiet _ 4 _ (by decide)] at path
  refine ⟨m5, path, l5, ?_⟩
  constructor
  all_goals
    simp (disch := decide) only [m5, m4, m3, m2, m1, m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer]

end Libp2p.IdxAdd.RISCV64
