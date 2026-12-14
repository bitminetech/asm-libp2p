import Proofs.IpCountRISCV64Setup

namespace Libp2p.IpCount.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)

structure LoopRegisters (t : Machine) (state cursor remaining : Address) (key : Key) (total : Address) : Prop where
  home : t.regs.get? .x10 = some state
  index : t.regs.get? .x13 = some cursor
  count : t.regs.get? .x14 = some remaining
  peer : t.regs.get? .x15 = some key.lo
  high : t.regs.get? .x7 = some key.hi
  family : t.regs.get? .x28 = some key.family
  totalReg : t.regs.get? .x16 = some total
  opened : t.regs.get? .x17 = some 1#64

theorem pc_written (base : Address) (i : Fin 24) (t : Machine) (r : Register)
    (v : RegisterType r) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem pc_jumped (base : Address) (i : Fin 24) (t : Machine) (target : Address) :
    (jumpAdvanced base i t target).regs.get? .PC = some target :=
  read_put _ _ _

theorem pc_fallen (base : Address) (i : Fin 24) (t : Machine) :
    (fallthrough base i t).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem reg_jumped (base : Address) (i : Fin 24) (t : Machine) (target : Address) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (jumpAdvanced base i t target).regs.get? r = t.regs.get? r := by
  rw [jumpAdvanced, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext,
    prepared, read_put_other _ _ _ _ notNext]

theorem reg_fallen (base : Address) (i : Fin 24) (t : Machine) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (fallthrough base i t).regs.get? r = t.regs.get? r := by
  rw [fallthrough, read_put_other _ _ _ _ notPC, prepared, read_put_other _ _ _ _ notNext]

theorem LoopRegisters.jump {t : Machine} {state cursor remaining : Address} {key : Key} {total : Address}
    (regs : LoopRegisters t state cursor remaining key total)
    (base : Address) (i : Fin 24) (target : Address) :
    LoopRegisters (jumpAdvanced base i t target) state cursor remaining key total := by
  constructor
  all_goals rw [reg_jumped _ _ _ _ _ (by decide) (by decide)]
  all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.high | exact regs.family | exact regs.totalReg | exact regs.opened

theorem LoopRegisters.fall {t : Machine} {state cursor remaining : Address} {key : Key} {total : Address}
    (regs : LoopRegisters t state cursor remaining key total)
    (base : Address) (i : Fin 24) :
    LoopRegisters (fallthrough base i t) state cursor remaining key total := by
  constructor
  all_goals rw [reg_fallen _ _ _ _ (by decide) (by decide)]
  all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.high | exact regs.family | exact regs.totalReg | exact regs.opened

theorem LoopRegisters.writeScratch {t : Machine} {state cursor remaining : Address} {key : Key} {total : Address}
    (regs : LoopRegisters t state cursor remaining key total)
    (base : Address) (i : Fin 24) (r : Register) (scratch : r = .x5 ∨ r = .x6)
    (v : RegisterType r) :
    LoopRegisters (writeAdvanced base i t r v) state cursor remaining key total := by
  rcases scratch with rfl | rfl
  all_goals
    constructor
    all_goals rw [read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.high | exact regs.family | exact regs.totalReg | exact regs.opened

theorem LoopRegisters.writeCursor {t : Machine} {state cursor remaining : Address} {key : Key} {total : Address}
    (regs : LoopRegisters t state cursor remaining key total) (base : Address) (i : Fin 24)
    (next : Address) :
    LoopRegisters (writeAdvanced base i t .x13 next) state next remaining key total := by
  constructor
  all_goals
    first
    | rw [read_written_same _ _ _ _ _ (by decide)]
    | rw [read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.high | exact regs.family | exact regs.totalReg | exact regs.opened

theorem LoopRegisters.writeCount {t : Machine} {state cursor remaining : Address} {key : Key} {total : Address}
    (regs : LoopRegisters t state cursor remaining key total) (base : Address) (i : Fin 24)
    (next : Address) :
    LoopRegisters (writeAdvanced base i t .x14 next) state cursor next key total := by
  constructor
  all_goals
    first
    | rw [read_written_same _ _ _ _ _ (by decide)]
    | rw [read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.high | exact regs.family | exact regs.totalReg | exact regs.opened

set_option maxHeartbeats 4000000 in
theorem LoopRegisters.increment {t : Machine} {state cursor remaining : Address} {key : Key} {total : Address}
    (regs : LoopRegisters t state cursor remaining key total) (base : Address) (i : Fin 24) :
    LoopRegisters (writeAdvanced base i t .x16 (total + 1)) state cursor remaining key (total + 1) := by
  constructor
  all_goals first
    | exact read_written_same _ _ _ _ _ (by decide)
    | exact (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (by
        first | exact regs.home | exact regs.index | exact regs.count | exact regs.peer | exact regs.high | exact regs.family | exact regs.opened)

theorem prepared_read_other (base : Address) (i : Fin 24) (t : Machine) (r : Register)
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

theorem reg7 (t : Machine) (value : Address) (known : t.regs.get? .x7 = some value) :
    (rX_bits (.Regidx 7)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x7 value known]

theorem reg28 (t : Machine) (value : Address) (known : t.regs.get? .x28 = some value) :
    (rX_bits (.Regidx 28)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x28 value known]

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
    (pc : t.regs.get? .PC = some (sitePC base 7)) (known : t.regs.get? .x14 = some remaining) :
    Prefix placement base stop state query output table count t [siteObservation base 7 t]
      (if remaining = 0#64 then jumpAdvanced base 7 t (sitePC base 21)
        else fallthrough base 7 t) := by
  have retire := branch_prefix entry stable (Stable.codeImage same entry.image)
    7 pc (.Regidx 14) (.Regidx 0) remaining 0#64 true 48 rfl
    (fun u regs => reg14 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x14 ≠ Register.nextPC)).trans known))
    (fun u _ => read_x0 u) (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (by exact evenOffset base 70 entry.even (by decide))
  simpa using retire

theorem address_step {placement : Placement} {s t : Machine}
    {base state query output stop cursor : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 8))
    (stateReg : t.regs.get? .x10 = some state) (cursorReg : t.regs.get? .x13 = some cursor) :
    Prefix placement base stop state query output table count t [siteObservation base 8 t] (writeAdvanced base 8 t .x5 (state + cursor)) := by
  apply write_prefix entry stable (Stable.codeImage same entry.image) 8 pc .x5 _ (by decide)
  intro writes safe
  let u := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  exact addRecordAddress _ _ state cursor
      (reg10 u _ (by rw [show u.regs = _ from regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x10 ≠ Register.nextPC)).trans stateReg))
      (reg13 u _ (by rw [show u.regs = _ from regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x13 ≠ Register.nextPC)).trans cursorReg))
      (put5 _ _)

theorem phase_step {placement : Placement} {s t : Machine}
    {base state query output stop ptr : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 9)) (pointer : t.regs.get? .x5 = some ptr)
    (borrow : Borrowed state query table count (ptr + 4#64) 4)
    (aligned : (ptr + 4#64).toNat % 4 = 0) :
    Prefix placement base stop state query output table count t [siteObservation base 9 t]
      (writeAdvanced base 9 t .x6 ((mappedBytes (placement.view t) (ptr + 4#64) 4).setWidth 64)) := by
  apply write_prefix entry stable (Stable.codeImage same entry.image) 9 pc .x6 _ (by decide)
  intro writes safe
  let u := prepared base 9 (applyPeerWrites t writes)
  have ready : Stable placement s u :=
    ((local_context stable (Stable.codeImage same entry.image) writes safe).1).put .nextPC _ rfl
  have regs := prepared_regs_peers base 9 t writes
  have grant := phase_for_boundary entry ready borrow aligned
    (reg5 u _ (by rw [show u.regs = _ from regs]; exact
      (prepared_read_other base 9 t _ (by decide : Register.x5 ≠ Register.nextPC)).trans pointer)) rfl
  change (vmem_read (.Regidx 5) 4#64 4 (.Load .Data) false false false).run u =
    .ok (.Ok (mappedBytes (placement.view (applyPeerWrites t writes)) (ptr + 4#64) 4)) u at grant
  rw [mappedBytes_peers placement t (ptr + 4#64) 4 writes (fun w h => (safe w h).2.2.1 _ _ borrow)] at grant
  exact loadPhase _ _ _ grant (put6 _ _)

theorem phase_branch {placement : Placement} {s t : Machine}
    {base state query output stop word expected : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 10))
    (wordReg : t.regs.get? .x6 = some word) (expectedReg : t.regs.get? .x17 = some expected) :
    Prefix placement base stop state query output table count t [siteObservation base 10 t]
      (if word ≠ expected then jumpAdvanced base 10 t (sitePC base 18)
        else fallthrough base 10 t) := by
  have retire := branch_prefix entry stable (Stable.codeImage same entry.image)
    10 pc (.Regidx 6) (.Regidx 17) word expected false 30 rfl
    (fun u regs => reg6 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x6 ≠ Register.nextPC)).trans wordReg))
    (fun u regs => reg17 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x17 ≠ Register.nextPC)).trans expectedReg))
    (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (by exact evenOffset base 62 entry.even (by decide))
  simpa using retire

theorem peer_branch {placement : Placement} {s t : Machine}
    {base state query output stop word key : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 12))
    (wordReg : t.regs.get? .x6 = some word) (expectedReg : t.regs.get? .x15 = some key) :
    Prefix placement base stop state query output table count t [siteObservation base 12 t]
      (if word ≠ key then jumpAdvanced base 12 t (sitePC base 18)
        else fallthrough base 12 t) := by
  have retire := branch_prefix entry stable (Stable.codeImage same entry.image)
    12 pc (.Regidx 6) (.Regidx 15) word key false 22 rfl
    (fun u regs => reg6 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x6 ≠ Register.nextPC)).trans wordReg))
    (fun u regs => reg15 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x15 ≠ Register.nextPC)).trans expectedReg))
    (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (by exact evenOffset base 62 entry.even (by decide))
  simpa using retire

theorem peer_step {placement : Placement} {s t : Machine}
    {base state query output stop ptr : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 11)) (pointer : t.regs.get? .x5 = some ptr)
    (borrow : Borrowed state query table count (ptr + 96#64) 8)
    (aligned : (ptr + 96#64).toNat % 8 = 0) :
    Prefix placement base stop state query output table count t [siteObservation base 11 t]
      (writeAdvanced base 11 t .x6 (mappedBytes (placement.view t) (ptr + 96#64) 8)) :=
  field_prefix entry stable (Stable.codeImage same entry.image) 11 pc
    (.Regidx 6) (.Regidx 5) 96 rfl rfl borrow aligned
    (fun u regs => reg5 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x5 ≠ Register.nextPC)).trans pointer))
    .x6 rfl (by decide) put6

theorem high_branch {placement : Placement} {s t : Machine}
    {base state query output stop word key : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 14))
    (wordReg : t.regs.get? .x6 = some word) (expectedReg : t.regs.get? .x7 = some key) :
    Prefix placement base stop state query output table count t [siteObservation base 14 t]
      (if word ≠ key then jumpAdvanced base 14 t (sitePC base 18)
        else fallthrough base 14 t) := by
  have retire := branch_prefix entry stable (Stable.codeImage same entry.image)
    14 pc (.Regidx 6) (.Regidx 7) word key false 14 rfl
    (fun u regs => reg6 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x6 ≠ Register.nextPC)).trans wordReg))
    (fun u regs => reg7 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x7 ≠ Register.nextPC)).trans expectedReg))
    (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (by exact evenOffset base 62 entry.even (by decide))
  simpa using retire

theorem high_step {placement : Placement} {s t : Machine}
    {base state query output stop ptr : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 13)) (pointer : t.regs.get? .x5 = some ptr)
    (borrow : Borrowed state query table count (ptr + 104#64) 8)
    (aligned : (ptr + 104#64).toNat % 8 = 0) :
    Prefix placement base stop state query output table count t [siteObservation base 13 t]
      (writeAdvanced base 13 t .x6 (mappedBytes (placement.view t) (ptr + 104#64) 8)) :=
  field_prefix entry stable (Stable.codeImage same entry.image) 13 pc
    (.Regidx 6) (.Regidx 5) 104 rfl rfl borrow aligned
    (fun u regs => reg5 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x5 ≠ Register.nextPC)).trans pointer))
    .x6 rfl (by decide) put6

theorem family_branch {placement : Placement} {s t : Machine}
    {base state query output stop word key : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 16))
    (wordReg : t.regs.get? .x6 = some word) (expectedReg : t.regs.get? .x28 = some key) :
    Prefix placement base stop state query output table count t [siteObservation base 16 t]
      (if word ≠ key then jumpAdvanced base 16 t (sitePC base 18)
        else fallthrough base 16 t) := by
  have retire := branch_prefix entry stable (Stable.codeImage same entry.image)
    16 pc (.Regidx 6) (.Regidx 28) word key false 6 rfl
    (fun u regs => reg6 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x6 ≠ Register.nextPC)).trans wordReg))
    (fun u regs => reg28 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x28 ≠ Register.nextPC)).trans expectedReg))
    (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
    (by exact evenOffset base 62 entry.even (by decide))
  simpa using retire

theorem family_step {placement : Placement} {s t : Machine}
    {base state query output stop ptr : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 15)) (pointer : t.regs.get? .x5 = some ptr)
    (borrow : Borrowed state query table count (ptr + 112#64) 8)
    (aligned : (ptr + 112#64).toNat % 8 = 0) :
    Prefix placement base stop state query output table count t [siteObservation base 15 t]
      (writeAdvanced base 15 t .x6 (mappedBytes (placement.view t) (ptr + 112#64) 8)) :=
  field_prefix entry stable (Stable.codeImage same entry.image) 15 pc
    (.Regidx 6) (.Regidx 5) 112 rfl rfl borrow aligned
    (fun u regs => reg5 u _ (by rw [regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x5 ≠ Register.nextPC)).trans pointer))
    .x6 rfl (by decide) put6

theorem count_match {placement : Placement} {s t : Machine}
    {base state query output stop total : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 17)) (known : t.regs.get? .x16 = some total) :
    Prefix placement base stop state query output table count t [siteObservation base 17 t]
      (writeAdvanced base 17 t .x16 (total + 1)) := by
  apply write_prefix entry stable (Stable.codeImage same entry.image) 17 pc .x16 _ (by decide)
  intro writes safe
  let u := prepared base 17 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 17 t writes
  exact ShellSize.RISCV64.execute_addi u _ (.Regidx 16) (.Regidx 16) 1 total
    (reg16 u _ (by rw [show u.regs = _ from regs]; exact
      (prepared_read_other _ _ _ _ (by decide : Register.x16 ≠ Register.nextPC)).trans known)) (by rfl)

theorem next_cursor {placement : Placement} {s t : Machine}
    {base state query output stop cursor : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 18))
    (known : t.regs.get? .x13 = some cursor) :
    Prefix placement base stop state query output table count t [siteObservation base 18 t] (writeAdvanced base 18 t .x13 (cursor + 184)) := by
  apply write_prefix entry stable (Stable.codeImage same entry.image) 18 pc .x13 _ (by decide)
  intro writes safe
  let u := prepared base 18 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 18 t writes
  exact advanceRecord _ _ cursor
      (reg13 u _ (by rw [show u.regs = _ from regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x13 ≠ Register.nextPC)).trans known))
      (put13 _ _)

theorem next_count {placement : Placement} {s t : Machine}
    {base state query output stop remaining : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 19))
    (known : t.regs.get? .x14 = some remaining) :
    Prefix placement base stop state query output table count t [siteObservation base 19 t] (writeAdvanced base 19 t .x14 (remaining - 1)) := by
  apply write_prefix entry stable (Stable.codeImage same entry.image) 19 pc .x14 _ (by decide)
  intro writes safe
  let u := prepared base 19 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 19 t writes
  exact subtractRemaining _ _ remaining
      (reg14 u _ (by rw [show u.regs = _ from regs]; exact (prepared_read_other _ _ _ _ (by decide : Register.x14 ≠ Register.nextPC)).trans known))
      (put14 _ _)

private theorem backward : 68#64 + sign_extend (m := 64) (-46#21) = 22#64 := by decide +kernel

theorem next_jump {placement : Placement} {s t : Machine}
    {base state query output stop : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 20)) :
    Prefix placement base stop state query output table count t [siteObservation base 20 t] (jumpAdvanced base 20 t (sitePC base 7)) :=
  jump_prefix entry stable (Stable.codeImage same entry.image) 20 pc (-46) rfl
    (by change (base + 68#64) + sign_extend (m := 64) (-46#21) = base + 22#64
        rw [BitVec.add_assoc, backward])
    (evenOffset base 22 entry.even (by decide))

end Libp2p.IpCount.RISCV64
