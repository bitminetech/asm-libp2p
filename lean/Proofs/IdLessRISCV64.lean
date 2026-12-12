import Proofs.IdLessRISCV64Support
import Proofs.VarintLengthRISCV64

namespace Libp2p.IdLess.RISCV64
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr aligned_offset)
open Libp2p.ShellSize.RISCV64 (executeScalar execute_add execute_addi execute_bltu execute_beqz)

inductive Segment (c : Call) (p : Placement) : Machine → List Observation → Machine → Prop
  | done (s) : Segment c p s [] s
  | next {s t f : Machine} {event : Observation} {rest : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
        Step c.base c.stop event (VarintLength.RISCV64.applyPeerWrites s writes)
          (VarintLength.RISCV64.applyPeerWrites t writes))
      (tail : Segment c p t rest f) :
      Segment c p s (event :: rest) f

private theorem Segment.trans {c : Call} {p : Placement} {s t f : Machine} {a b : List Observation}
    (front : Segment c p s a t) (rest : Segment c p t b f) : Segment c p s (a ++ b) f := by
  induction front with
  | done => exact rest
  | next step _ ih => exact .next step (ih rest)

private theorem Segment.close {c : Call} {p : Placement} {s t : Machine} {a : List Observation}
    (front : Segment c p s a t) (returned : t.regs.get? .PC = some c.stop) :
    ClosedExecution c.base c.stop (PeerSafe c p) s a t := by
  induction front with
  | done => exact .done _ returned
  | next step _ ih => exact .next step (ih returned)

private theorem closedEvent {c : Call} {p : Placement} {s t : Machine} {site : Fin 22} {i : Nat}
    (step : ClosedSingle c p site s t) (observed : observe c.base (siteAt site) s = eventAt c (site, i)) :
    Segment c p s [eventAt c (site, i)] t := by
  rw [← observed]
  exact .next step (.done t)

private theorem pc_after {base : Address} (i j : Fin 22) (t : Machine)
    (r : Register) (v : RegisterType r)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

private theorem fallAfter {base : Address} (i j : Fin 22) (t : Machine)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (fallthrough base i t).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

private theorem readFall (base : Address) (i : Fin 22) (t : Machine)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (fallthrough base i t).regs.get? r = t.regs.get? r := by
  simp only [fallthrough, prepared, read_put_other _ _ _ _ (Ne.symm pc),
    read_put_other _ _ _ _ (Ne.symm next)]

private theorem wordNat {n : Nat} (h : n ≤ capacity) : (BitVec.ofNat 64 n).toNat = n := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

private theorem readR10 (m : Machine) (value : Address) (known : m.regs.get? .x10 = some value) :
    (rX_bits (.Regidx 10)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
    exact run_read m .x10 _ known

private theorem readR11 (m : Machine) (value : Address) (known : m.regs.get? .x11 = some value) :
    (rX_bits (.Regidx 11)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
    exact run_read m .x11 _ known

private theorem readR12 (m : Machine) (value : Address) (known : m.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
    exact run_read m .x12 _ known

private theorem readR13 (m : Machine) (value : Address) (known : m.regs.get? .x13 = some value) :
    (rX_bits (.Regidx 13)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
    exact run_read m .x13 _ known

private theorem readR14 (m : Machine) (value : Address) (known : m.regs.get? .x14 = some value) :
    (rX_bits (.Regidx 14)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
    exact run_read m .x14 _ known

private theorem readR15 (m : Machine) (value : Address) (known : m.regs.get? .x15 = some value) :
    (rX_bits (.Regidx 15)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
    exact run_read m .x15 _ known

private theorem readR16 (m : Machine) (value : Address) (known : m.regs.get? .x16 = some value) :
    (rX_bits (.Regidx 16)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x16 _ known] <;>
    exact run_read m .x16 _ known

private theorem readR17 (m : Machine) (value : Address) (known : m.regs.get? .x17 = some value) :
    (rX_bits (.Regidx 17)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x17 _ known] <;>
    exact run_read m .x17 _ known

private theorem readPrepared {base : Address} {m t : Machine} {i : Fin 22} {r : Register}
    {value : RegisterType r} (regs : m.regs = (prepared base i t).regs)
    (different : r ≠ .nextPC) (previous : t.regs.get? r = some value) :
    m.regs.get? r = some value := by
  rw [regs, prepared, read_put_other _ _ _ _ different]
  exact previous

private theorem relTarget (base : Address) (i j : Fin 22) (delta : Address)
    (same : BitVec.ofNat 64 (siteAt i).offset + delta = BitVec.ofNat 64 (siteAt j).offset) :
    sitePC base i + delta = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc, same]

private theorem destEven {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (i : Fin 22) (even : (siteAt i).offset % 2 = 0) :
    Sail.BitVec.access (sitePC c.base i) 0 = 0#1 :=
  aligned_offset c.base b.even _ even

private theorem jumpRelative {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (im : ImageMapped (p.view t) c.base)
    (i j : Fin 22) (pc : t.regs.get? .PC = some (sitePC c.base i)) (delta : BitVec 21)
    (shape : (siteAt i).scalar = .JAL (delta, .Regidx 0))
    (same : BitVec.ofNat 64 (siteAt i).offset + sign_extend (m := 64) delta =
      BitVec.ofNat 64 (siteAt j).offset)
    (even : (siteAt j).offset % 2 = 0) :
    ClosedSingle c p i t (jumpAdvanced c.base i t (sitePC c.base j)) := by
  apply closedJump b stable im i pc _
  intro m st regs
  rw [shape]
  have atNext : m.regs.get? .nextPC = some (sequentialTarget c.base i) := by rw [regs]; exact read_put _ _ _
  exact VarintLength.RISCV64.execute_relative_jump m _ _ _ delta
    (readPrepared regs (by decide) pc) atNext (relTarget c.base i j _ same)
    (destEven b j even) ⟨(b.profile m st).1, (b.profile m st).2⟩

private theorem branchUnsigned {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (im : ImageMapped (p.view t) c.base)
    (i j : Fin 22) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (delta : BitVec 13) (left right : regidx)
    (shape : (siteAt i).scalar = .BTYPE (delta, right, left, .BLTU))
    (same : BitVec.ofNat 64 (siteAt i).offset + sign_extend (m := 64) delta =
      BitVec.ofNat 64 (siteAt j).offset)
    (even : (siteAt j).offset % 2 = 0) (a z : Address)
    (readL : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits left).run m = .ok a m)
    (readR : ∀ m : Machine, m.regs = (prepared c.base i t).regs → (rX_bits right).run m = .ok z m) :
    ClosedSingle c p i t (if a.toNat < z.toNat then jumpAdvanced c.base i t (sitePC c.base j)
      else fallthrough c.base i t) := by
  have branch (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base i t).regs) :
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ())
        (if a.toNat < z.toNat then put m .nextPC (sitePC c.base j) else m) := by
    rw [shape]
    exact execute_bltu m _ a z left right delta _ (readPrepared regs (by decide) pc)
      (readL m regs) (readR m regs) (relTarget c.base i j _ same) (destEven b j even) (b.profile m st).1
  by_cases take : a.toNat < z.toNat
  · rw [if_pos take]
    exact closedJump b stable im i pc _ (fun m st regs => by simpa [take] using branch m st regs)
  · rw [if_neg take]
    exact closedFall b stable im i pc (fun m st regs => by simpa [take] using branch m st regs)

private theorem branchZero {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (im : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 6)) (value : Address)
    (limit : t.regs.get? .x14 = some value) :
    ClosedSingle c p 6 t (if value = 0#64 then jumpAdvanced c.base 6 t (sitePC c.base 15)
      else fallthrough c.base 6 t) := by
  have branch (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 6 t).regs) :
      (executeScalar (siteAt 6).scalar).run m = .ok (.Retire_Success ())
        (if value = 0#64 then put m .nextPC (sitePC c.base 15) else m) := by
    exact execute_beqz m _ value (.Regidx 14) 26 _ (readPrepared regs (by decide) pc)
      (readR14 m _ (readPrepared regs (by decide) limit)) (relTarget c.base 6 15 _ (by decide +kernel))
      (destEven b 15 (by decide)) (b.profile m st).1
  by_cases take : value = 0#64
  · rw [if_pos take]
    exact closedJump b stable im 6 pc _ (fun m st regs => by simpa [take] using branch m st regs)
  · rw [if_neg take]
    exact closedFall b stable im 6 pc (fun m st regs => by simpa [take] using branch m st regs)

structure Active (c : Call) (p : Placement) (s t : Machine) (i : Fin 22) : Prop where
  stable : Stable p s t
  mem : t.mem = s.mem
  pc : t.regs.get? .PC = some (sitePC c.base i)

private theorem Active.image {c : Call} {p : Placement} {s t : Machine} {i : Fin 22}
    (a : Active c p s t i) (im : ImageMapped (p.view s) c.base) : ImageMapped (p.view t) c.base :=
  MemStable.image a.mem im

private theorem Active.write {c : Call} {p : Placement} {s t : Machine} {i j : Fin 22}
    (a : Active c p s t i) (r : Register) (v : RegisterType r) (vol : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active c p s (writeAdvanced c.base i t r v) j :=
  ⟨stable_write a.stable c.base i r v vol, a.mem, pc_after i j t r v adjacent⟩

private theorem Active.jump {c : Call} {p : Placement} {s t : Machine} {i j : Fin 22}
    (a : Active c p s t i) :
    Active c p s (jumpAdvanced c.base i t (sitePC c.base j)) j :=
  ⟨stable_branch a.stable c.base i _, a.mem, read_put _ _ _⟩

private theorem Active.fall {c : Call} {p : Placement} {s t : Machine} {i j : Fin 22}
    (a : Active c p s t i) (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active c p s (fallthrough c.base i t) j :=
  ⟨stable_fallthrough a.stable c.base i, a.mem, fallAfter i j t adjacent⟩

macro "carryReg" : tactic =>
  `(tactic| first
    | rw [readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)]; assumption
    | rw [readJumped _ _ _ _ _ (by decide) (by decide)]; assumption
    | rw [readFall _ _ _ _ (by decide) (by decide)]; assumption
    | exact readAdvancedSame _ _ _ _ _ (by decide))

structure LoopInv (c : Call) (p : Placement) (s t : Machine)
    (index : Nat) (left right : List UInt8) : Prop where
  active : Active c p s t 6
  leftTail : left = c.input.left.drop index
  rightTail : right = c.input.right.drop index
  leftBound : index ≤ c.input.left.length
  rightBound : index ≤ c.input.right.length
  result : less c.input.left c.input.right = less left right
  lp : t.regs.get? .x10 = some (atByte c.left index)
  rp : t.regs.get? .x12 = some (atByte c.right index)
  ln : t.regs.get? .x11 = some (BitVec.ofNat 64 c.input.left.length)
  rn : t.regs.get? .x13 = some (BitVec.ofNat 64 c.input.right.length)
  remaining : t.regs.get? .x14 = some (BitVec.ofNat 64 (min left.length right.length))
  output : t.regs.get? .x17 = some c.output

private theorem init {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) :
    ∃ next, Segment c p s ((initialSites c).map (fun i => eventAt c (i, 0))) next ∧
      LoopInv c p s next 0 c.input.left c.input.right := by
  let l := BitVec.ofNat 64 c.input.left.length
  let r := BitVec.ofNat 64 c.input.right.length
  let a := writeAdvanced c.base 0 s .x11 l
  let d := writeAdvanced c.base 1 a .x13 r
  let q := writeAdvanced c.base 2 d .x17 c.output
  let t := writeAdvanced c.base 3 q .x14 l
  have a0 : Active c p s s 0 := ⟨Stable.refl p s, rfl, by simpa [sitePC, siteAt, sites] using b.initialPC⟩
  have a1 : Active c p s a 1 := a0.write .x11 l rfl (by decide)
  have a2 : Active c p s d 2 := a1.write .x13 r rfl (by decide)
  have a3 : Active c p s q 3 := a2.write .x17 c.output rfl (by decide)
  have a4 : Active c p s t 4 := a3.write .x14 l rfl (by decide)
  have rs0 : s.regs.get? .x11 = some c.leftLength := b.initialLeftLength
  have rs1 : a.regs.get? .x13 = some c.rightLength := by
    have initial := b.initialRightLength
    carryReg
  have out2 : d.regs.get? .x14 = some c.output := by
    have out1 : a.regs.get? .x14 = some c.output := by
      have initial := b.initialOutput
      carryReg
    carryReg
  have l3 : q.regs.get? .x11 = some l := by
    have l1 : a.regs.get? .x11 = some l := by carryReg
    have l2 : d.regs.get? .x11 = some l := by carryReg
    carryReg
  have r3 : q.regs.get? .x13 = some r := by
    have r2 : d.regs.get? .x13 = some r := by carryReg
    carryReg
  have l4 : t.regs.get? .x11 = some l := by carryReg
  have r4 : t.regs.get? .x13 = some r := by carryReg
  have o4 : t.regs.get? .x17 = some c.output := by
    have o3 : q.regs.get? .x17 = some c.output := by carryReg
    carryReg
  have lp4 : t.regs.get? .x10 = some (atByte c.left 0) := by
    have initial : s.regs.get? .x10 = some (atByte c.left 0) := by simpa [atByte] using b.initialLeft
    have p1 : a.regs.get? .x10 = some (atByte c.left 0) := by carryReg
    have p2 : d.regs.get? .x10 = some (atByte c.left 0) := by carryReg
    have p3 : q.regs.get? .x10 = some (atByte c.left 0) := by carryReg
    carryReg
  have rp4 : t.regs.get? .x12 = some (atByte c.right 0) := by
    have initial : s.regs.get? .x12 = some (atByte c.right 0) := by simpa [atByte] using b.initialRight
    have p1 : a.regs.get? .x12 = some (atByte c.right 0) := by carryReg
    have p2 : d.regs.get? .x12 = some (atByte c.right 0) := by carryReg
    have p3 : q.regs.get? .x12 = some (atByte c.right 0) := by carryReg
    carryReg
  have load0 : ClosedSingle c p 0 s a := by
    apply closedLoad b a0.stable im 0 a0.pc 0 (.Regidx 11) (.Regidx 11) .x11 (by decide) rfl
      c.leftLength c.leftLength (BitVec.add_zero _) .leftLength l b.leftLengthValue l
    · intro m regs
      exact readR11 m _ (readPrepared regs (by decide) rs0)
    · intro m
      rfl
  have load1 : ClosedSingle c p 1 a d := by
    have data : mappedBytes (p.view a) c.rightLength 8 = r := by
      rw [MemStable.view a1.mem]
      exact b.rightLengthValue
    apply closedLoad b a1.stable (a1.image im) 1 a1.pc 0 (.Regidx 13) (.Regidx 13) .x13 (by decide) rfl
      c.rightLength c.rightLength (BitVec.add_zero _) .rightLength r data r
    · intro m regs
      exact readR13 m _ (readPrepared regs (by decide) rs1)
    · intro m
      rfl
  have move2 : ClosedSingle c p 2 d q := by
    apply closedWrite b a2.stable (a2.image im) 2 a2.pc .x17 c.output (by decide)
    intro m regs
    apply execute_add m (.Regidx 0) (.Regidx 14) (.Regidx 17) 0 c.output _
      rfl (readR14 m _ (readPrepared regs (by decide) out2))
    change (wX_bits (.Regidx 17) (0#64 + c.output)).run m = _
    rw [BitVec.zero_add]
    rfl
  have move3 : ClosedSingle c p 3 q t := by
    apply closedWrite b a3.stable (a3.image im) 3 a3.pc .x14 l (by decide)
    intro m regs
    apply execute_add m (.Regidx 0) (.Regidx 11) (.Regidx 14) 0 l _
      rfl (readR11 m _ (readPrepared regs (by decide) l3))
    change (wX_bits (.Regidx 14) (0#64 + l)).run m = _
    rw [BitVec.zero_add]
    rfl
  have e0 := closedEvent (i := 0) load0 (by
    change Observation.mk _ _ ((s.regs.get? .x11).map _) = _
    rw [rs0]; rfl)
  have e1 := closedEvent (i := 0) load1 (by
    change Observation.mk _ _ ((a.regs.get? .x13).map _) = _
    rw [rs1]; rfl)
  have e2 := closedEvent (i := 0) move2 rfl
  have e3 := closedEvent (i := 0) move3 rfl
  have front := e0.trans (e1.trans (e2.trans e3))
  have branch := branchUnsigned b a4.stable (a4.image im) 4 6 a4.pc 6 (.Regidx 11) (.Regidx 13)
    rfl (by decide +kernel) (by decide) l r (fun m regs => readR11 m _ (readPrepared regs (by decide) l4))
    (fun m regs => readR13 m _ (readPrepared regs (by decide) r4))
  rw [wordNat c.input.leftFits, wordNat c.input.rightFits] at branch
  by_cases lt : c.input.left.length < c.input.right.length
  · rw [if_pos lt] at branch
    let next := jumpAdvanced c.base 4 t (sitePC c.base 6)
    refine ⟨next, ?_, ⟨a4.jump, rfl, rfl, Nat.zero_le _, Nat.zero_le _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa only [initialSites, if_pos lt] using front.trans (closedEvent (i := 0) branch rfl)
    · carryReg
    · carryReg
    · carryReg
    · carryReg
    · rw [Nat.min_eq_left (Nat.le_of_lt lt)]
      have length : t.regs.get? .x14 = some l := by carryReg
      carryReg
    · carryReg
  · rw [if_neg lt] at branch
    let u := fallthrough c.base 4 t
    let next := writeAdvanced c.base 5 u .x14 r
    have a5 : Active c p s u 5 := a4.fall (by decide)
    have a6 : Active c p s next 6 := a5.write .x14 r rfl (by decide)
    have r5 : u.regs.get? .x13 = some r := by carryReg
    have move5 : ClosedSingle c p 5 u next := by
      apply closedWrite b a5.stable (a5.image im) 5 a5.pc .x14 r (by decide)
      intro m regs
      apply execute_add m (.Regidx 0) (.Regidx 13) (.Regidx 14) 0 r _
        rfl (readR13 m _ (readPrepared regs (by decide) r5))
      change (wX_bits (.Regidx 14) (0#64 + r)).run m = _
      rw [BitVec.zero_add]
      rfl
    refine ⟨next, ?_, ⟨a6, rfl, rfl, Nat.zero_le _, Nat.zero_le _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa only [initialSites, if_neg lt] using front.trans
        ((closedEvent (i := 0) branch rfl).trans (closedEvent (i := 0) move5 rfl))
    · have lp5 : u.regs.get? .x10 = some (atByte c.left 0) := by carryReg
      carryReg
    · have rp5 : u.regs.get? .x12 = some (atByte c.right 0) := by carryReg
      carryReg
    · have l5 : u.regs.get? .x11 = some l := by carryReg
      carryReg
    · carryReg
    · rw [Nat.min_eq_right (Nat.le_of_not_gt lt)]
      carryReg
    · have out5 : u.regs.get? .x17 = some c.output := by carryReg
      carryReg

structure Complete (c : Call) (p : Placement) (s final : Machine) (result : Bool) : Prop where
  stable : Stable p s final
  status : final.regs.get? .x10 = some 0#64
  returned : final.regs.get? .PC = some c.stop
  memory : final.mem = (patchWord s (p.physical c.output) (if result then 1 else 0)).mem

private theorem lastTwo {c : Call} {p : Placement} {s t : Machine} (b : Boundary c p s)
    (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 20)) (index : Nat) :
    ∃ final, Segment c p t [eventAt c (20, index), eventAt c (21, index)] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.regs.get? .PC = some c.stop ∧ final.mem = t.mem := by
  let zeroed := writeAdvanced c.base 20 t .x10 0#64
  have zeroStep : ClosedSingle c p 20 t zeroed := by
    apply closedWrite b stable loaded 20 pc .x10 0 (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  have stableZero := stable_write stable c.base 20 .x10 0 (by decide)
  have imageZero : ImageMapped (p.view zeroed) c.base := imageAfterWrite 20 .x10 0 loaded
  have pc21 : zeroed.regs.get? .PC = some (sitePC c.base 21) := pc_after 20 21 t .x10 0 (by decide)
  let final := jumpAdvanced c.base 21 zeroed c.stop
  have returnStep : ClosedSingle c p 21 zeroed final := by
    apply closedJump b stableZero imageZero 21 pc21 c.stop
    intro m stablePrepared regs
    have link := (stablePrepared.1.registers .x1 rfl).trans b.initialReturn
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 21) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 21)
      link next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2⟩
  refine ⟨final, (closedEvent zeroStep rfl).trans (closedEvent returnStep rfl),
    stable_branch stableZero c.base 21 c.stop, ?_, read_put _ _ _, rfl⟩
  have state : zeroed.regs.get? .x10 = some 0#64 := by carryReg
  carryReg

private theorem writeResult {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 19) (im : ImageMapped (p.view s) c.base)
    (index : Nat) (result : Bool) (out : t.regs.get? .x17 = some c.output)
    (val : t.regs.get? .x15 = some (if result then 1 else 0)) :
    ∃ final, Segment c p t [eventAt c (19, index), eventAt c (20, index), eventAt c (21, index)] final ∧
      Complete c p s final result := by
  let v : Address := if result then 1 else 0
  let w := storedOutput c.base (p.physical c.output) v 19 t
  have store : ClosedSingle c p 19 t w := by
    apply closedOutput b a.stable (a.image im) 19 a.pc (.Regidx 15) (.Regidx 17) 0 rfl c.output
      (BitVec.add_zero _) v
    · intro m regs
      exact readR17 m _ (readPrepared regs (by decide) out)
    · intro m regs
      exact readR15 m _ (readPrepared regs (by decide) val)
  have event : observe c.base (siteAt 19) t = eventAt c (19, index) := by
    change Observation.mk _ _ ((t.regs.get? .x17).map _) = _
    rw [out]
    rfl
  have stableOut : Stable p s w := (stable_patch_output b (a.stable.put .nextPC _ rfl) v).put .PC _ rfl
  have imOut : ImageMapped (p.view w) c.base := image_patched_output b (a.image im) v
  have pc20 : w.regs.get? .PC = some (sitePC c.base 20) := by
    rw [← next_pc c.base 19 20 (by decide)]
    exact read_put _ _ _
  obtain ⟨final, rest, fs, status, returned, memory⟩ := lastTwo b stableOut imOut pc20 index
  refine ⟨final, (closedEvent store event).trans rest, ⟨fs, status, returned, ?_⟩⟩
  rw [memory]
  exact patchWord_mem_congr _ _ _ _ a.mem

private theorem finish {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) (index : Nat) (result : Bool)
    (a : Active c p s t (if result then 18 else 16)) (out : t.regs.get? .x17 = some c.output) :
    ∃ final, Segment c p t ((finishSites result).map (fun i => eventAt c (i, index))) final ∧
      Complete c p s final result := by
  cases result with
  | true =>
    have a18 : Active c p s t 18 := a
    let u := writeAdvanced c.base 18 t .x15 1#64
    have one : ClosedSingle c p 18 t u := by
      apply closedWrite b a18.stable (a18.image im) 18 a18.pc .x15 1 (by decide)
      intro m _
      exact execute_addi m (put m .x15 1) (.Regidx 0) (.Regidx 15) 1 0 rfl rfl
    have a19 : Active c p s u 19 := a18.write .x15 1 rfl (by decide)
    obtain ⟨final, rest, doneState⟩ := writeResult b a19 im index true (by carryReg) (by
      change u.regs.get? .x15 = some 1#64; carryReg)
    exact ⟨final, (closedEvent one rfl).trans rest, doneState⟩
  | false =>
    have a16 : Active c p s t 16 := a
    let u := writeAdvanced c.base 16 t .x15 0#64
    let v := jumpAdvanced c.base 17 u (sitePC c.base 19)
    have zero : ClosedSingle c p 16 t u := by
      apply closedWrite b a16.stable (a16.image im) 16 a16.pc .x15 0 (by decide)
      intro m _
      exact execute_addi m (put m .x15 0) (.Regidx 0) (.Regidx 15) 0 0 rfl rfl
    have a17 : Active c p s u 17 := a16.write .x15 0 rfl (by decide)
    have jump := jumpRelative b a17.stable (a17.image im) 17 19 a17.pc 4 rfl (by decide +kernel) (by decide)
    have a19 : Active c p s v 19 := a17.jump
    have out17 : u.regs.get? .x17 = some c.output := by carryReg
    have val17 : u.regs.get? .x15 = some 0#64 := by carryReg
    obtain ⟨final, rest, doneState⟩ := writeResult b a19 im index false (by carryReg) (by
      change v.regs.get? .x15 = some 0#64; carryReg)
    exact ⟨final, (closedEvent zero rfl).trans ((closedEvent jump rfl).trans rest), doneState⟩

private theorem testLimit {c : Call} {p : Placement} {s t : Machine} {i : Nat}
    {l r : List UInt8} (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (inv : LoopInv c p s t i l r) (empty : Bool)
    (test : (BitVec.ofNat 64 (min l.length r.length) = 0#64) ↔ empty = true) :
    ∃ u, Segment c p t [eventAt c (6, i)] u ∧ Active c p s u (if empty then 15 else 7) ∧
      (∀ reg, .PC ≠ reg → .nextPC ≠ reg → u.regs.get? reg = t.regs.get? reg) := by
  have step := branchZero b inv.active.stable (inv.active.image im) inv.active.pc _ inv.remaining
  cases empty with
  | false =>
    have nz : BitVec.ofNat 64 (min l.length r.length) ≠ 0#64 := by simpa using test
    rw [if_neg nz] at step
    exact ⟨_, closedEvent step rfl, inv.active.fall (by decide), readFall c.base 6 t⟩
  | true =>
    have z : BitVec.ofNat 64 (min l.length r.length) = 0#64 := by simpa using test
    rw [if_pos z] at step
    exact ⟨_, closedEvent step rfl, inv.active.jump, readJumped c.base 6 t _⟩

private theorem exhausted {c : Call} {p : Placement} {s t : Machine} {i : Nat} {l r : List UInt8}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) (inv : LoopInv c p s t i l r)
    (empty : min l.length r.length = 0) (result : Bool)
    (cmp : (c.input.left.length < c.input.right.length) ↔ result = true) :
    ∃ final, Segment c p t (([6, 15] ++ finishSites result).map (fun site => eventAt c (site, i))) final ∧
      Complete c p s final result := by
  obtain ⟨u, one, a15, regs⟩ := testLimit b im inv true (by simp [empty])
  let ln := BitVec.ofNat 64 c.input.left.length
  let rn := BitVec.ofNat 64 c.input.right.length
  have left := (regs .x11 (by decide) (by decide)).trans inv.ln
  have right := (regs .x13 (by decide) (by decide)).trans inv.rn
  have out := (regs .x17 (by decide) (by decide)).trans inv.output
  have step := branchUnsigned b a15.stable (a15.image im) 15 18 a15.pc 8 (.Regidx 11) (.Regidx 13)
    rfl (by decide +kernel) (by decide) ln rn (fun m h => readR11 m _ (readPrepared h (by decide) left))
    (fun m h => readR13 m _ (readPrepared h (by decide) right))
  rw [wordNat c.input.leftFits, wordNat c.input.rightFits] at step
  cases result with
  | false =>
    have no : ¬ c.input.left.length < c.input.right.length := by simpa using cmp
    rw [if_neg no] at step
    let v := fallthrough c.base 15 u
    have a16 : Active c p s v 16 := a15.fall (by decide)
    obtain ⟨final, rest, doneState⟩ := finish b im i false a16 (by carryReg)
    exact ⟨final, one.trans ((closedEvent step rfl).trans rest), doneState⟩
  | true =>
    have yes : c.input.left.length < c.input.right.length := by simpa using cmp
    rw [if_pos yes] at step
    let v := jumpAdvanced c.base 15 u (sitePC c.base 18)
    have a18 : Active c p s v 18 := a15.jump
    obtain ⟨final, rest, doneState⟩ := finish b im i true a18 (by carryReg)
    exact ⟨final, one.trans ((closedEvent step rfl).trans rest), doneState⟩

structure Compared (c : Call) (p : Placement) (s t : Machine) (i : Nat)
    (x y : UInt8) (remaining : Address) : Prop where
  active : Active c p s t 11
  lx : t.regs.get? .x15 = some (x.toBitVec.setWidth 64)
  ry : t.regs.get? .x16 = some (y.toBitVec.setWidth 64)
  lp : t.regs.get? .x10 = some (atByte c.left (i + 1))
  rp : t.regs.get? .x12 = some (atByte c.right (i + 1))
  ln : t.regs.get? .x11 = some (BitVec.ofNat 64 c.input.left.length)
  rn : t.regs.get? .x13 = some (BitVec.ofNat 64 c.input.right.length)
  out : t.regs.get? .x17 = some c.output
  rem : t.regs.get? .x14 = some remaining

private theorem addIndex (addr : Address) (i : Nat) : atByte addr i + 1#64 = atByte addr (i + 1) := by
  simp [atByte, BitVec.ofNat_add, BitVec.add_assoc]

private theorem scan {c : Call} {p : Placement} {s t : Machine} (b : Boundary c p s)
    (im : ImageMapped (p.view s) c.base) (i : Nat) (x y : UInt8) (xs ys : List UInt8)
    (inv : LoopInv c p s t i (x :: xs) (y :: ys))
    (il : i < c.input.left.length) (ir : i < c.input.right.length)
    (xl : c.input.left[i] = x) (yr : c.input.right[i] = y) :
    ∃ v, Segment c p t ([6, 7, 8, 9, 10].map (fun site => eventAt c (site, i))) v ∧
      Compared c p s v i x y (BitVec.ofNat 64 (min xs.length ys.length + 1)) := by
  let rem := BitVec.ofNat 64 (min xs.length ys.length + 1)
  have rem6 : t.regs.get? .x14 = some rem := by
    simpa [rem, Nat.add_min_add_right] using inv.remaining
  have nonempty : rem ≠ 0#64 := by
    have hi : min xs.length ys.length + 1 ≤ capacity := by
      have fits := c.input.leftFits
      have len := congrArg List.length inv.leftTail
      simp only [List.length_drop, List.length_cons] at len
      have small := Nat.min_le_left xs.length ys.length
      omega
    intro eq
    have zero := congrArg BitVec.toNat eq
    change (BitVec.ofNat 64 (min xs.length ys.length + 1)).toNat = 0 at zero
    rw [wordNat hi] at zero
    omega
  obtain ⟨u, tested, a7, regs⟩ := testLimit b im inv false (by
    simp only [Bool.false_eq_true, iff_false]
    simpa [rem, Nat.add_min_add_right] using nonempty)
  let lx := x.toBitVec.setWidth 64
  let ry := y.toBitVec.setWidth 64
  let v := writeAdvanced c.base 7 u .x15 lx
  let w := writeAdvanced c.base 8 v .x16 ry
  let q := writeAdvanced c.base 9 w .x10 (atByte c.left (i + 1))
  let last := writeAdvanced c.base 10 q .x12 (atByte c.right (i + 1))
  have a8 : Active c p s v 8 := a7.write .x15 lx rfl (by decide)
  have a9 : Active c p s w 9 := a8.write .x16 ry rfl (by decide)
  have a10 : Active c p s q 10 := a9.write .x10 _ rfl (by decide)
  have a11 : Active c p s last 11 := a10.write .x12 _ rfl (by decide)
  have lp7 := (regs .x10 (by decide) (by decide)).trans inv.lp
  have rp7 := (regs .x12 (by decide) (by decide)).trans inv.rp
  have rp8 : v.regs.get? .x12 = some (atByte c.right i) := by carryReg
  have lp8 : v.regs.get? .x10 = some (atByte c.left i) := by carryReg
  have lp9 : w.regs.get? .x10 = some (atByte c.left i) := by carryReg
  have rp9 : w.regs.get? .x12 = some (atByte c.right i) := by carryReg
  have rp10 : q.regs.get? .x12 = some (atByte c.right i) := by carryReg
  have load7 : ClosedSingle c p 7 u v := by
    have value : mappedBytes (p.view u) (atByte c.left i) 1 = x.toBitVec := by
      rw [MemStable.view a7.mem, b.leftByte ⟨i, il⟩]
      exact congrArg UInt8.toBitVec xl
    apply closedLoadByte b a7.stable (a7.image im) 7 a7.pc (.Regidx 10) (.Regidx 15) .x15 (by decide) rfl
      (atByte c.left i) (.left ⟨i, il⟩) x.toBitVec value lx
    · intro m h
      exact readR10 m _ (readPrepared h (by decide) lp7)
    · intro m
      rfl
  have load8 : ClosedSingle c p 8 v w := by
    have value : mappedBytes (p.view v) (atByte c.right i) 1 = y.toBitVec := by
      rw [MemStable.view a8.mem, b.rightByte ⟨i, ir⟩]
      exact congrArg UInt8.toBitVec yr
    apply closedLoadByte b a8.stable (a8.image im) 8 a8.pc (.Regidx 12) (.Regidx 16) .x16 (by decide) rfl
      (atByte c.right i) (.right ⟨i, ir⟩) y.toBitVec value ry
    · intro m h
      exact readR12 m _ (readPrepared h (by decide) rp8)
    · intro m
      rfl
  have inc9 : ClosedSingle c p 9 w q := by
    apply closedWrite b a9.stable (a9.image im) 9 a9.pc .x10 _ (by decide)
    intro m h
    apply execute_addi m _ (.Regidx 10) (.Regidx 10) 1 (atByte c.left i)
      (readR10 m _ (readPrepared h (by decide) lp9))
    change (wX_bits (.Regidx 10) (atByte c.left i + 1#64)).run m = _
    rw [addIndex]
    rfl
  have inc10 : ClosedSingle c p 10 q last := by
    apply closedWrite b a10.stable (a10.image im) 10 a10.pc .x12 _ (by decide)
    intro m h
    apply execute_addi m _ (.Regidx 12) (.Regidx 12) 1 (atByte c.right i)
      (readR12 m _ (readPrepared h (by decide) rp10))
    change (wX_bits (.Regidx 12) (atByte c.right i + 1#64)).run m = _
    rw [addIndex]
    rfl
  have e7 := closedEvent (i := i) load7 (by
    change Observation.mk _ _ ((u.regs.get? .x10).map _) = _
    rw [lp7]; rfl)
  have e8 := closedEvent (i := i) load8 (by
    change Observation.mk _ _ ((v.regs.get? .x12).map _) = _
    rw [rp8]; rfl)
  refine ⟨last, tested.trans (e7.trans (e8.trans ((closedEvent inc9 rfl).trans (closedEvent inc10 rfl)))),
    a11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have l8 : v.regs.get? .x15 = some lx := by carryReg
    have l9 : w.regs.get? .x15 = some lx := by carryReg
    have l10 : q.regs.get? .x15 = some lx := by carryReg
    carryReg
  · have r9 : w.regs.get? .x16 = some ry := by carryReg
    have r10 : q.regs.get? .x16 = some ry := by carryReg
    carryReg
  · have ptr : q.regs.get? .x10 = some (atByte c.left (i + 1)) := by carryReg
    carryReg
  · carryReg
  · have ln7 := (regs .x11 (by decide) (by decide)).trans inv.ln
    have ln8 : v.regs.get? .x11 = some (BitVec.ofNat 64 c.input.left.length) := by carryReg
    have ln9 : w.regs.get? .x11 = some (BitVec.ofNat 64 c.input.left.length) := by carryReg
    have ln10 : q.regs.get? .x11 = some (BitVec.ofNat 64 c.input.left.length) := by carryReg
    carryReg
  · have rn7 := (regs .x13 (by decide) (by decide)).trans inv.rn
    have rn8 : v.regs.get? .x13 = some (BitVec.ofNat 64 c.input.right.length) := by carryReg
    have rn9 : w.regs.get? .x13 = some (BitVec.ofNat 64 c.input.right.length) := by carryReg
    have rn10 : q.regs.get? .x13 = some (BitVec.ofNat 64 c.input.right.length) := by carryReg
    carryReg
  · have out7 := (regs .x17 (by decide) (by decide)).trans inv.output
    have out8 : v.regs.get? .x17 = some c.output := by carryReg
    have out9 : w.regs.get? .x17 = some c.output := by carryReg
    have out10 : q.regs.get? .x17 = some c.output := by carryReg
    carryReg
  · have rem7 := (regs .x14 (by decide) (by decide)).trans rem6
    have rem8 : v.regs.get? .x14 = some rem := by carryReg
    have rem9 : w.regs.get? .x14 = some rem := by carryReg
    have rem10 : q.regs.get? .x14 = some rem := by carryReg
    carryReg

private theorem byteNat (v : UInt8) : (v.toBitVec.setWidth 64 : BitVec 64).toNat = v.toNat := by simp

private theorem nextIteration {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (i n : Nat) (active : Active c p s t 13)
    (rem : t.regs.get? .x14 = some (BitVec.ofNat 64 (n + 1))) :
    ∃ u, Segment c p t [eventAt c (13, i), eventAt c (14, i)] u ∧
      Active c p s u 6 ∧ u.regs.get? .x14 = some (BitVec.ofNat 64 n) ∧
      (∀ reg, .PC ≠ reg → .nextPC ≠ reg → .x14 ≠ reg → u.regs.get? reg = t.regs.get? reg) := by
  let value := BitVec.ofNat 64 n
  let v := writeAdvanced c.base 13 t .x14 value
  let u := jumpAdvanced c.base 14 v (sitePC c.base 6)
  have a14 : Active c p s v 14 := active.write .x14 value rfl (by decide)
  have dec : ClosedSingle c p 13 t v := by
    apply closedWrite b active.stable (active.image im) 13 active.pc .x14 value (by decide)
    intro m h
    apply execute_addi m _ (.Regidx 14) (.Regidx 14) (-1) (BitVec.ofNat 64 (n + 1))
      (readR14 m _ (readPrepared h (by decide) rem))
    change (wX_bits (.Regidx 14) (BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64)).run m = _
    have count : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = value := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      change value + (1#64 + 0xffffffffffffffff#64) = value
      rw [show 1#64 + 0xffffffffffffffff#64 = 0#64 by decide +kernel, BitVec.add_zero]
    rw [count]
    rfl
  have jump := jumpRelative b a14.stable (a14.image im) 14 6 a14.pc (-24) rfl (by decide +kernel) (by decide)
  have rv : v.regs.get? .x14 = some value := by carryReg
  refine ⟨u, (closedEvent dec rfl).trans (closedEvent jump rfl), a14.jump, ?_, ?_⟩
  · carryReg
  · intro reg pc next count
    rw [readJumped _ _ _ _ _ pc next, readAdvancedOther _ _ _ _ _ _ pc next count]

private theorem loop {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (l r : List UInt8) (i : Nat) (t : Machine) (inv : LoopInv c p s t i l r) :
    ∃ final, Segment c p t ((loopSites i l r).map (eventAt c)) final ∧
      Complete c p s final (less c.input.left c.input.right) := by
  have lenL := congrArg List.length inv.leftTail
  have lenR := congrArg List.length inv.rightTail
  have boundL := inv.leftBound
  have boundR := inv.rightBound
  simp only [List.length_drop] at lenL lenR
  induction l generalizing r i t with
  | nil =>
    cases r with
    | nil =>
      have cmp : ¬c.input.left.length < c.input.right.length := by simp at lenL lenR; omega
      rw [inv.result]
      exact exhausted b im inv (by simp) false (by simp [cmp])
    | cons y ys =>
      have cmp : c.input.left.length < c.input.right.length := by simp at lenL lenR; omega
      rw [inv.result]
      exact exhausted b im inv (by simp) true (by simp [cmp])
  | cons x xs ih =>
    cases r with
    | nil =>
      have cmp : ¬c.input.left.length < c.input.right.length := by simp at lenL lenR; omega
      rw [inv.result]
      exact exhausted b im inv (by simp) false (by simp [cmp])
    | cons y ys =>
      simp only [List.length_cons] at lenL lenR
      have il : i < c.input.left.length := by omega
      have ir : i < c.input.right.length := by omega
      have xl : c.input.left[i] = x := by
        have eq := congrArg (fun l : List UInt8 => l[0]?) inv.leftTail
        simpa [List.getElem?_drop, List.getElem?_eq_getElem il] using eq.symm
      have yr : c.input.right[i] = y := by
        have eq := congrArg (fun l : List UInt8 => l[0]?) inv.rightTail
        simpa [List.getElem?_drop, List.getElem?_eq_getElem ir] using eq.symm
      obtain ⟨u, front, fact⟩ := scan b im i x y xs ys inv il ir xl yr
      have branch11 := branchUnsigned b fact.active.stable (fact.active.image im) 11 18 fact.active.pc 20
        (.Regidx 15) (.Regidx 16) rfl (by decide +kernel) (by decide) (x.toBitVec.setWidth 64)
        (y.toBitVec.setWidth 64) (fun m h => readR15 m _ (readPrepared h (by decide) fact.lx))
        (fun m h => readR16 m _ (readPrepared h (by decide) fact.ry))
      rw [byteNat, byteNat] at branch11
      by_cases lt : x.toNat < y.toNat
      · rw [if_pos lt] at branch11
        let t18 := jumpAdvanced c.base 11 u (sitePC c.base 18)
        have a18 : Active c p s t18 18 := fact.active.jump
        have out11 := fact.out
        obtain ⟨final, rest, doneState⟩ := finish b im i true a18 (by carryReg)
        have result : less c.input.left c.input.right = true := by
          rw [inv.result]
          have ne : x ≠ y := fun eq => Nat.ne_of_lt lt (congrArg UInt8.toNat eq)
          simp [less, ne, lt]
        refine ⟨final, ?_, result.symm ▸ doneState⟩
        simpa [loopSites, lt, List.map_append, List.map_map] using
          front.trans ((closedEvent branch11 rfl).trans rest)
      · rw [if_neg lt] at branch11
        let v := fallthrough c.base 11 u
        have a12 : Active c p s v 12 := fact.active.fall (by decide)
        have lx11 := fact.lx
        have ry11 := fact.ry
        have out11 := fact.out
        have lx12 : v.regs.get? .x15 = some (x.toBitVec.setWidth 64) := by carryReg
        have ry12 : v.regs.get? .x16 = some (y.toBitVec.setWidth 64) := by carryReg
        have out12 : v.regs.get? .x17 = some c.output := by carryReg
        have branch12 := branchUnsigned b a12.stable (a12.image im) 12 16 a12.pc 12
          (.Regidx 16) (.Regidx 15) rfl (by decide +kernel) (by decide) (y.toBitVec.setWidth 64)
          (x.toBitVec.setWidth 64) (fun m h => readR16 m _ (readPrepared h (by decide) ry12))
          (fun m h => readR15 m _ (readPrepared h (by decide) lx12))
        rw [byteNat, byteNat] at branch12
        by_cases gt : y.toNat < x.toNat
        · rw [if_pos gt] at branch12
          let t16 := jumpAdvanced c.base 12 v (sitePC c.base 16)
          have a16 : Active c p s t16 16 := a12.jump
          obtain ⟨final, rest, doneState⟩ := finish b im i false a16 (by carryReg)
          have result : less c.input.left c.input.right = false := by
            rw [inv.result]
            have ne : x ≠ y := fun eq => Nat.ne_of_gt gt (congrArg UInt8.toNat eq)
            simp [less, ne, lt]
          refine ⟨final, ?_, result.symm ▸ doneState⟩
          simpa [loopSites, lt, gt, List.map_append, List.map_map] using
            front.trans ((closedEvent branch11 rfl).trans ((closedEvent branch12 rfl).trans rest))
        · rw [if_neg gt] at branch12
          let w := fallthrough c.base 12 v
          have a13 : Active c p s w 13 := a12.fall (by decide)
          have rem11 := fact.rem
          have rem12 : v.regs.get? .x14 = some (BitVec.ofNat 64 (min xs.length ys.length + 1)) := by carryReg
          have rem13 : w.regs.get? .x14 = some (BitVec.ofNat 64 (min xs.length ys.length + 1)) := by carryReg
          obtain ⟨next, advance, a6, remaining, registers⟩ := nextIteration b im i _ a13 rem13
          have tailLeft : xs = c.input.left.drop (i + 1) := by
            rw [← List.drop_drop, ← inv.leftTail]; rfl
          have tailRight : ys = c.input.right.drop (i + 1) := by
            rw [← List.drop_drop, ← inv.rightTail]; rfl
          have result : less c.input.left c.input.right = less xs ys := by
            rw [inv.result]
            have eq : x = y := UInt8.toNat_inj.mp (by omega)
            simp [less, eq]
          have nextReg (r : Register) (pc : .PC ≠ r) (npc : .nextPC ≠ r) (n : .x14 ≠ r) :
              next.regs.get? r = u.regs.get? r :=
            (registers r pc npc n).trans ((readFall _ _ _ _ pc npc).trans (readFall _ _ _ _ pc npc))
          have nextInv : LoopInv c p s next (i + 1) xs ys :=
            ⟨a6, tailLeft, tailRight, il, ir, result,
              (nextReg .x10 (by decide) (by decide) (by decide)).trans fact.lp,
              (nextReg .x12 (by decide) (by decide) (by decide)).trans fact.rp,
              (nextReg .x11 (by decide) (by decide) (by decide)).trans fact.ln,
              (nextReg .x13 (by decide) (by decide) (by decide)).trans fact.rn,
              remaining, (nextReg .x17 (by decide) (by decide) (by decide)).trans fact.out⟩
          obtain ⟨final, rest, doneState⟩ := ih ys (i + 1) next nextInv il ir
            (by simpa [List.length_drop] using congrArg List.length tailLeft)
            (by simpa [List.length_drop] using congrArg List.length tailRight)
          refine ⟨final, ?_, doneState⟩
          simpa [loopSites, lt, gt, List.map_append, List.map_map] using
            front.trans ((closedEvent branch11 rfl).trans ((closedEvent branch12 rfl).trans (advance.trans rest)))

theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (callTrace c) final ∧
      Complete c p s final (less c.input.left c.input.right) := by
  obtain ⟨next, first, inv⟩ := init b im
  obtain ⟨final, rest, doneState⟩ := loop b im c.input.left c.input.right 0 next inv
  refine ⟨final, ?_, doneState⟩
  have front := (first.trans rest).close doneState.returned
  simpa [callTrace, List.map_append, List.map_map] using front

end Libp2p.IdLess.RISCV64
