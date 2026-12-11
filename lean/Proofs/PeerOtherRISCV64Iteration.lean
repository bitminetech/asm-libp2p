import Proofs.PeerOtherRISCV64Setup

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)

structure LoopRegisters (t : Machine) (state cursor remaining key excluded : Address) : Prop where
  home : t.regs.get? .x10 = some state
  index : t.regs.get? .x13 = some cursor
  count : t.regs.get? .x14 = some remaining
  peer : t.regs.get? .x15 = some key
  exclude : t.regs.get? .x16 = some excluded
  opened : t.regs.get? .x17 = some 6#64

theorem pc_written (base : Address) (i : Fin 20) (t : Machine) (r : Register)
    (v : RegisterType r) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem pc_jumped (base : Address) (i : Fin 20) (t : Machine) (target : Address) :
    (jumpAdvanced base i t target).regs.get? .PC = some target :=
  read_put _ _ _

theorem pc_fallen (base : Address) (i : Fin 20) (t : Machine) :
    (fallthrough base i t).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem reg_jumped (base : Address) (i : Fin 20) (t : Machine) (target : Address) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (jumpAdvanced base i t target).regs.get? r = t.regs.get? r := by
  rw [jumpAdvanced, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext,
    prepared, read_put_other _ _ _ _ notNext]

theorem reg_fallen (base : Address) (i : Fin 20) (t : Machine) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (fallthrough base i t).regs.get? r = t.regs.get? r := by
  rw [fallthrough, read_put_other _ _ _ _ notPC, prepared, read_put_other _ _ _ _ notNext]

theorem LoopRegisters.jump {t : Machine} {state cursor remaining key excluded : Address}
    (regs : LoopRegisters t state cursor remaining key excluded)
    (base : Address) (i : Fin 20) (target : Address) :
    LoopRegisters (jumpAdvanced base i t target) state cursor remaining key excluded := by
  constructor
  all_goals rw [reg_jumped _ _ _ _ _ (by decide) (by decide)]
  all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.exclude | exact regs.opened

theorem LoopRegisters.fall {t : Machine} {state cursor remaining key excluded : Address}
    (regs : LoopRegisters t state cursor remaining key excluded)
    (base : Address) (i : Fin 20) :
    LoopRegisters (fallthrough base i t) state cursor remaining key excluded := by
  constructor
  all_goals rw [reg_fallen _ _ _ _ (by decide) (by decide)]
  all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.exclude | exact regs.opened

theorem LoopRegisters.writeScratch {t : Machine} {state cursor remaining key excluded : Address}
    (regs : LoopRegisters t state cursor remaining key excluded)
    (base : Address) (i : Fin 20) (r : Register) (scratch : r = .x5 ∨ r = .x6)
    (v : RegisterType r) :
    LoopRegisters (writeAdvanced base i t r v) state cursor remaining key excluded := by
  rcases scratch with rfl | rfl
  all_goals
    constructor
    all_goals rw [read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.exclude | exact regs.opened

theorem LoopRegisters.writeCursor {t : Machine} {state cursor remaining key excluded : Address}
    (regs : LoopRegisters t state cursor remaining key excluded) (base : Address) (i : Fin 20)
    (next : Address) :
    LoopRegisters (writeAdvanced base i t .x13 next) state next remaining key excluded := by
  constructor
  all_goals
    first
    | rw [read_written_same _ _ _ _ _ (by decide)]
    | rw [read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.exclude | exact regs.opened

theorem LoopRegisters.writeCount {t : Machine} {state cursor remaining key excluded : Address}
    (regs : LoopRegisters t state cursor remaining key excluded) (base : Address) (i : Fin 20)
    (next : Address) :
    LoopRegisters (writeAdvanced base i t .x14 next) state cursor next key excluded := by
  constructor
  all_goals
    first
    | rw [read_written_same _ _ _ _ _ (by decide)]
    | rw [read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.exclude | exact regs.opened

theorem prepared_read_other (base : Address) (i : Fin 20) (t : Machine) (r : Register)
    (notNext : r ≠ .nextPC) : (prepared base i t).regs.get? r = t.regs.get? r :=
  read_put_other _ _ _ _ notNext

theorem reg5 (t : Machine) (value : Address) (known : t.regs.get? .x5 = some value) :
    (rX_bits (.Regidx 5)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x5 value known]

theorem reg6 (t : Machine) (value : Address) (known : t.regs.get? .x6 = some value) :
    (rX_bits (.Regidx 6)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x6 value known]

theorem reg10 (t : Machine) (value : Address) (known : t.regs.get? .x10 = some value) :
    (rX_bits (.Regidx 10)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x10 value known]

theorem reg12 (t : Machine) (value : Address) (known : t.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x12 value known]

theorem reg13 (t : Machine) (value : Address) (known : t.regs.get? .x13 = some value) :
    (rX_bits (.Regidx 13)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x13 value known]

theorem reg14 (t : Machine) (value : Address) (known : t.regs.get? .x14 = some value) :
    (rX_bits (.Regidx 14)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x14 value known]

theorem reg15 (t : Machine) (value : Address) (known : t.regs.get? .x15 = some value) :
    (rX_bits (.Regidx 15)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x15 value known]

theorem reg16 (t : Machine) (value : Address) (known : t.regs.get? .x16 = some value) :
    (rX_bits (.Regidx 16)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x16 value known]

theorem reg17 (t : Machine) (value : Address) (known : t.regs.get? .x17 = some value) :
    (rX_bits (.Regidx 17)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x17 value known]

theorem put5 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 5) value).run t = .ok () (put t .x5 value) := rfl

theorem put6 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 6) value).run t = .ok () (put t .x6 value) := rfl

theorem put10 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 10) value).run t = .ok () (put t .x10 value) := rfl

theorem put13 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 13) value).run t = .ok () (put t .x13 value) := rfl

theorem put14 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 14) value).run t = .ok () (put t .x14 value) := rfl

private theorem evenOffset (base : Address) (offset : Nat) (even : base.toNat % 2 = 0)
    (aligned : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 :=
  Libp2p.VarintLength.RISCV64.aligned_offset base even offset aligned

theorem count_branch {placement : Placement} {s t : Machine}
    {base state query output stop remaining : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (known : t.regs.get? .x14 = some remaining) :
    Prefix placement base stop state query output table count t [siteObservation base 5 t]
      (if remaining = 0#64 then jumpAdvanced base 5 t (sitePC base 16)
        else fallthrough base 5 t) := by
  have retire := branch_prefix entry stable (Stable.codeImage same entry.image)
    5 pc (.Regidx 14) (.Regidx 0) remaining 0#64 true 36 rfl
    (fun u regs => reg14 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x14 ≠ Register.nextPC)).trans known))
    (fun u _ => read_x0 u) (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (by exact evenOffset base 52 entry.even (by decide))
  simpa using retire

theorem exclude_branch {placement : Placement} {s t : Machine}
    {base state query output stop cursor excluded : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 6))
    (cursorReg : t.regs.get? .x13 = some cursor) (excludeReg : t.regs.get? .x16 = some excluded) :
    Prefix placement base stop state query output table count t [siteObservation base 6 t]
      (if cursor = excluded then jumpAdvanced base 6 t (sitePC base 13) else fallthrough base 6 t) := by
  have retire := branch_prefix entry stable (Stable.codeImage same entry.image)
    6 pc (.Regidx 13) (.Regidx 16) cursor excluded true 26 rfl
    (fun u regs => reg13 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x13 ≠ Register.nextPC)).trans cursorReg))
    (fun u regs => reg16 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x16 ≠ Register.nextPC)).trans excludeReg))
    (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (by exact evenOffset base 44 entry.even (by decide))
  simpa using retire

theorem address_step {placement : Placement} {s t : Machine}
    {base state query output stop cursor : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 7))
    (stateReg : t.regs.get? .x10 = some state) (cursorReg : t.regs.get? .x13 = some cursor) :
    Prefix placement base stop state query output table count t [siteObservation base 7 t] (writeAdvanced base 7 t .x5 (state + cursor)) := by
  apply write_prefix entry stable (Stable.codeImage same entry.image) 7 pc .x5 _ (by decide)
  intro writes safe
  let u := prepared base 7 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 7 t writes
  exact addRecordAddress _ _ state cursor
      (reg10 u _ (by rw [show u.regs = _ from regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x10 ≠ Register.nextPC)).trans stateReg))
      (reg13 u _ (by rw [show u.regs = _ from regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x13 ≠ Register.nextPC)).trans cursorReg))
      (put5 _ _)

theorem phase_step {placement : Placement} {s t : Machine}
    {base state query output stop ptr : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 8)) (pointer : t.regs.get? .x5 = some ptr)
    (borrow : Borrowed state query table count (ptr + 4#64) 4)
    (aligned : (ptr + 4#64).toNat % 4 = 0) :
    Prefix placement base stop state query output table count t [siteObservation base 8 t]
      (writeAdvanced base 8 t .x6 ((mappedBytes (placement.view t) (ptr + 4#64) 4).setWidth 64)) := by
  apply write_prefix entry stable (Stable.codeImage same entry.image) 8 pc .x6 _ (by decide)
  intro writes safe
  let u := prepared base 8 (applyPeerWrites t writes)
  have ready : Stable placement s u :=
    ((local_context stable (Stable.codeImage same entry.image) writes safe).1).put .nextPC _ rfl
  have regs := prepared_regs_peers base 8 t writes
  have grant := phase_for_boundary entry ready borrow aligned
    (reg5 u _ (by rw [show u.regs = _ from regs]; exact
      (prepared_read_other base 8 t _ (by decide : Register.x5 ≠ Register.nextPC)).trans pointer)) rfl
  change (vmem_read (.Regidx 5) 4#64 4 (.Load .Data) false false false).run u =
    .ok (.Ok (mappedBytes (placement.view (applyPeerWrites t writes)) (ptr + 4#64) 4)) u at grant
  rw [mappedBytes_peers placement t (ptr + 4#64) 4 writes (fun w h => (safe w h).2.2.1 _ _ borrow)] at grant
  exact loadPhase _ _ _ grant (put6 _ _)

theorem phase_branch {placement : Placement} {s t : Machine}
    {base state query output stop word expected : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 9))
    (wordReg : t.regs.get? .x6 = some word) (expectedReg : t.regs.get? .x17 = some expected) :
    Prefix placement base stop state query output table count t [siteObservation base 9 t]
      (if word ≠ expected then jumpAdvanced base 9 t (sitePC base 13)
        else fallthrough base 9 t) := by
  have retire := branch_prefix entry stable (Stable.codeImage same entry.image)
    9 pc (.Regidx 6) (.Regidx 17) word expected false 14 rfl
    (fun u regs => reg6 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x6 ≠ Register.nextPC)).trans wordReg))
    (fun u regs => reg17 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x17 ≠ Register.nextPC)).trans expectedReg))
    (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (by exact evenOffset base 44 entry.even (by decide))
  simpa using retire

theorem peer_branch {placement : Placement} {s t : Machine}
    {base state query output stop word key : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 11))
    (wordReg : t.regs.get? .x6 = some word) (expectedReg : t.regs.get? .x15 = some key) :
    Prefix placement base stop state query output table count t [siteObservation base 11 t]
      (if word ≠ key then jumpAdvanced base 11 t (sitePC base 13)
        else fallthrough base 11 t) := by
  have retire := branch_prefix entry stable (Stable.codeImage same entry.image)
    11 pc (.Regidx 6) (.Regidx 15) word key false 6 rfl
    (fun u regs => reg6 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x6 ≠ Register.nextPC)).trans wordReg))
    (fun u regs => reg15 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x15 ≠ Register.nextPC)).trans expectedReg))
    (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (by exact evenOffset base 44 entry.even (by decide))
  simpa using retire

theorem peer_step {placement : Placement} {s t : Machine}
    {base state query output stop ptr : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 10)) (pointer : t.regs.get? .x5 = some ptr)
    (borrow : Borrowed state query table count (ptr + 16#64) 8)
    (aligned : (ptr + 16#64).toNat % 8 = 0) :
    Prefix placement base stop state query output table count t [siteObservation base 10 t]
      (writeAdvanced base 10 t .x6 (mappedBytes (placement.view t) (ptr + 16#64) 8)) :=
  field_prefix entry stable (Stable.codeImage same entry.image) 10 pc
    (.Regidx 6) (.Regidx 5) 16 rfl rfl borrow aligned
    (fun u regs => reg5 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x5 ≠ Register.nextPC)).trans pointer))
    .x6 rfl (by decide) put6

theorem match_jump {placement : Placement} {s t : Machine}
    {base state query output stop : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 12)) :
    Prefix placement base stop state query output table count t [siteObservation base 12 t] (jumpAdvanced base 12 t (sitePC base 17)) :=
  jump_prefix entry stable (Stable.codeImage same entry.image) 12 pc 12 rfl
    (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (evenOffset base 54 entry.even (by decide))

theorem absent_step {placement : Placement} {s t : Machine}
    {base state query output stop : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 16)) :
    Prefix placement base stop state query output table count t [siteObservation base 16 t] (writeAdvanced base 16 t .x13 0#64) :=
  constant_prefix entry stable (Stable.codeImage same entry.image) 16 pc
    (.Regidx 13) .x13 (by decide) rfl 0 rfl put13

theorem next_cursor {placement : Placement} {s t : Machine}
    {base state query output stop cursor : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 13))
    (known : t.regs.get? .x13 = some cursor) :
    Prefix placement base stop state query output table count t [siteObservation base 13 t] (writeAdvanced base 13 t .x13 (cursor + 1680)) := by
  apply write_prefix entry stable (Stable.codeImage same entry.image) 13 pc .x13 _ (by decide)
  intro writes safe
  let u := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  exact advanceRecord _ _ cursor
      (reg13 u _ (by rw [show u.regs = _ from regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x13 ≠ Register.nextPC)).trans known))
      (put13 _ _)

theorem next_count {placement : Placement} {s t : Machine}
    {base state query output stop remaining : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 14))
    (known : t.regs.get? .x14 = some remaining) :
    Prefix placement base stop state query output table count t [siteObservation base 14 t] (writeAdvanced base 14 t .x14 (remaining - 1)) := by
  apply write_prefix entry stable (Stable.codeImage same entry.image) 14 pc .x14 _ (by decide)
  intro writes safe
  let u := prepared base 14 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 14 t writes
  exact subtractRemaining _ _ remaining
      (reg14 u _ (by rw [show u.regs = _ from regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x14 ≠ Register.nextPC)).trans known))
      (put14 _ _)

private theorem backward : 50#64 + sign_extend (m := 64) (-34#21) = 16#64 := by decide +kernel

theorem next_jump {placement : Placement} {s t : Machine}
    {base state query output stop : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 15)) :
    Prefix placement base stop state query output table count t [siteObservation base 15 t] (jumpAdvanced base 15 t (sitePC base 5)) :=
  jump_prefix entry stable (Stable.codeImage same entry.image) 15 pc (-34) rfl
    (by change (base + 50#64) + sign_extend (m := 64) (-34#21) = base + 16#64
        rw [BitVec.add_assoc, backward])
    (evenOffset base 16 entry.even (by decide))

end Libp2p.PeerOther.RISCV64
