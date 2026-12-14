import Proofs.HashRISCV64Support
import Proofs.VarintLengthRISCV64

namespace Libp2p.Hash.RISCV64
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr aligned_offset)
open Libp2p.ShellSize.RISCV64 (executeScalar execute_addi execute_beqz execute_lui execute_multiply)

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
    (destEven b j even) ⟨(b.profile m st).1, (b.profile m st).2.1⟩

private theorem branchZero {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (im : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 12)) (value : Address)
    (limit : t.regs.get?  .x11 = some value) :
    ClosedSingle c p 12 t (if value = 0#64 then jumpAdvanced c.base 12 t (sitePC c.base 19)
      else fallthrough c.base 12 t) := by
  have branch (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 12 t).regs) :
      (executeScalar (siteAt 12).scalar).run m = .ok (.Retire_Success ())
        (if value = 0#64 then put m .nextPC (sitePC c.base 19) else m) := by
    exact execute_beqz m _ value (.Regidx 11) 18 _ (readPrepared regs (by decide) pc)
      (readR11 m _ (readPrepared regs (by decide) limit)) (relTarget c.base 12 19 _ (by decide +kernel))
      (destEven b 19 (by decide)) (b.profile m st).1
  by_cases take : value = 0#64
  · rw [if_pos take]
    exact closedJump b stable im 12 pc _ (fun m st regs => by simpa [take] using branch m st regs)
  · rw [if_neg take]
    exact closedFall b stable im 12 pc (fun m st regs => by simpa [take] using branch m st regs)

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

private theorem executeShift (s after : Machine) (imm : BitVec 6) (src dst : regidx)
    (x : BitVec 64) (first : (rX_bits src).run s = .ok x s)
    (write : (wX_bits dst (x <<< imm.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP imm src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, first, run_pure]
  have shifted : Sail.shift_bits_left x (Sail.BitVec.extractLsb imm ((Functions.log2_xlen : Int) - 1).toNat 0) = x <<< imm.toNat := by
    have slice : Sail.BitVec.extractLsb imm ((Functions.log2_xlen : Int) - 1).toNat 0 = imm := by
      change imm.extractLsb' 0 6 = imm
      exact BitVec.extractLsb'_eq_self
    rw [slice]
    rfl
  rw [shifted, write]
  rfl

private theorem executeXor (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x ^^^ y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .XOR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

structure LoopInv (c : Call) (p : Placement) (s t : Machine) (i n : Nat) : Prop where
  active : Active c p s t 12
  range : i + n = c.input.length
  cursor : t.regs.get? .x10 = some (atByte c.bytes i)
  remaining : t.regs.get? .x11 = some (BitVec.ofNat 64 n)
  out : t.regs.get? .x12 = some c.output
  acc : t.regs.get? .x13 = some ((c.input.take i).foldl mix offsetBasis)
  factor : t.regs.get? .x14 = some prime

private theorem init {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) :
    ∃ next, Segment c p s (initialSites.map (fun site => eventAt c (site, 0))) next ∧
      LoopInv c p s next 0 c.input.length := by
  let count := BitVec.ofNat 64 c.input.length
  have a0 : Active c p s s 0 := ⟨Stable.refl p s, rfl, by simpa [sitePC, siteAt, sites] using b.initialPC⟩
  let t0 := s
  let t1 := writeAdvanced c.base 0 t0 .x11 count
  have a1 : Active c p s t1 1 := a0.write .x11 count (by decide) (by decide)
  have load : ClosedSingle c p 0 t0 t1 := by
    apply closedLoad b a0.stable im 0 a0.pc 0 (.Regidx 11) (.Regidx 11) .x11 (by decide) rfl
      c.count c.count (BitVec.add_zero _) .count count b.countValue count
    · intro m regs
      exact readR11 m _ (readPrepared regs (by decide) b.initialCount)
    · intro m
      rfl
  have observed : observe c.base (siteAt 0) t0 = eventAt c (0, 0) := by
    change Observation.mk _ _ ((s.regs.get? .x11).map _) = _
    rw [b.initialCount]
    rfl
  let v1 : Address := sign_extend (m := 64) ((0xffcbf : BitVec 20) ++ 0#12)
  let t2 := writeAdvanced c.base 1 t1 .x13 v1
  have a2 : Active c p s t2 2 := a1.write .x13 v1 (by decide) (by decide)
  have op1 : ClosedSingle c p 1 t1 t2 := by
    apply closedWrite b a1.stable (a1.image im) 1 a1.pc .x13 v1 (by decide)
    intro m _
    exact execute_lui m (.Regidx 13) 0xffcbf _ rfl
  let v2 : Address := v1 + sign_extend (m := 64) (0x29d : BitVec 12)
  let t3 := writeAdvanced c.base 2 t2 .x13 v2
  have a3 : Active c p s t3 3 := a2.write .x13 v2 (by decide) (by decide)
  have op2 : ClosedSingle c p 2 t2 t3 := by
    apply closedWrite b a2.stable (a2.image im) 2 a2.pc .x13 v2 (by decide)
    intro m regs
    have previous : t2.regs.get? .x13 = some v1 := by carryReg
    exact execute_addi m _ (.Regidx 13) (.Regidx 13) 0x29d v1
      (readR13 m _ (readPrepared regs (by decide) previous)) rfl
  let v3 : Address := v2 <<< (14 : Nat)
  let t4 := writeAdvanced c.base 3 t3 .x13 v3
  have a4 : Active c p s t4 4 := a3.write .x13 v3 (by decide) (by decide)
  have op3 : ClosedSingle c p 3 t3 t4 := by
    apply closedWrite b a3.stable (a3.image im) 3 a3.pc .x13 v3 (by decide)
    intro m regs
    have previous : t3.regs.get? .x13 = some v2 := by carryReg
    exact executeShift m _ 14 (.Regidx 13) (.Regidx 13) v2
      (readR13 m _ (readPrepared regs (by decide) previous)) rfl
  let v4 : Address := v3 + sign_extend (m := 64) (0x921 : BitVec 12)
  let t5 := writeAdvanced c.base 4 t4 .x13 v4
  have a5 : Active c p s t5 5 := a4.write .x13 v4 (by decide) (by decide)
  have op4 : ClosedSingle c p 4 t4 t5 := by
    apply closedWrite b a4.stable (a4.image im) 4 a4.pc .x13 v4 (by decide)
    intro m regs
    have previous : t4.regs.get? .x13 = some v3 := by carryReg
    exact execute_addi m _ (.Regidx 13) (.Regidx 13) 0x921 v3
      (readR13 m _ (readPrepared regs (by decide) previous)) rfl
  let v5 : Address := v4 <<< (13 : Nat)
  let t6 := writeAdvanced c.base 5 t5 .x13 v5
  have a6 : Active c p s t6 6 := a5.write .x13 v5 (by decide) (by decide)
  have op5 : ClosedSingle c p 5 t5 t6 := by
    apply closedWrite b a5.stable (a5.image im) 5 a5.pc .x13 v5 (by decide)
    intro m regs
    have previous : t5.regs.get? .x13 = some v4 := by carryReg
    exact executeShift m _ 13 (.Regidx 13) (.Regidx 13) v4
      (readR13 m _ (readPrepared regs (by decide) previous)) rfl
  let v6 : Address := v5 + sign_extend (m := 64) (0x111 : BitVec 12)
  let t7 := writeAdvanced c.base 6 t6 .x13 v6
  have a7 : Active c p s t7 7 := a6.write .x13 v6 (by decide) (by decide)
  have op6 : ClosedSingle c p 6 t6 t7 := by
    apply closedWrite b a6.stable (a6.image im) 6 a6.pc .x13 v6 (by decide)
    intro m regs
    have previous : t6.regs.get? .x13 = some v5 := by carryReg
    exact execute_addi m _ (.Regidx 13) (.Regidx 13) 0x111 v5
      (readR13 m _ (readPrepared regs (by decide) previous)) rfl
  let v7 : Address := v6 <<< (13 : Nat)
  let t8 := writeAdvanced c.base 7 t7 .x13 v7
  have a8 : Active c p s t8 8 := a7.write .x13 v7 (by decide) (by decide)
  have op7 : ClosedSingle c p 7 t7 t8 := by
    apply closedWrite b a7.stable (a7.image im) 7 a7.pc .x13 v7 (by decide)
    intro m regs
    have previous : t7.regs.get? .x13 = some v6 := by carryReg
    exact executeShift m _ 13 (.Regidx 13) (.Regidx 13) v6
      (readR13 m _ (readPrepared regs (by decide) previous)) rfl
  let v8 : Address := v7 + sign_extend (m := 64) (0x325 : BitVec 12)
  let t9 := writeAdvanced c.base 8 t8 .x13 v8
  have a9 : Active c p s t9 9 := a8.write .x13 v8 (by decide) (by decide)
  have op8 : ClosedSingle c p 8 t8 t9 := by
    apply closedWrite b a8.stable (a8.image im) 8 a8.pc .x13 v8 (by decide)
    intro m regs
    have previous : t8.regs.get? .x13 = some v7 := by carryReg
    exact execute_addi m _ (.Regidx 13) (.Regidx 13) 0x325 v7
      (readR13 m _ (readPrepared regs (by decide) previous)) rfl
  let v9 : Address := 1
  let t10 := writeAdvanced c.base 9 t9 .x14 v9
  have a10 : Active c p s t10 10 := a9.write .x14 v9 (by decide) (by decide)
  have op9 : ClosedSingle c p 9 t9 t10 := by
    apply closedWrite b a9.stable (a9.image im) 9 a9.pc .x14 v9 (by decide)
    intro m _
    exact execute_addi m _ (.Regidx 0) (.Regidx 14) 1 0 rfl rfl
  let v10 : Address := v9 <<< (40 : Nat)
  let t11 := writeAdvanced c.base 10 t10 .x14 v10
  have a11 : Active c p s t11 11 := a10.write .x14 v10 (by decide) (by decide)
  have op10 : ClosedSingle c p 10 t10 t11 := by
    apply closedWrite b a10.stable (a10.image im) 10 a10.pc .x14 v10 (by decide)
    intro m regs
    have previous : t10.regs.get? .x14 = some v9 := by carryReg
    exact executeShift m _ 40 (.Regidx 14) (.Regidx 14) v9
      (readR14 m _ (readPrepared regs (by decide) previous)) rfl
  let v11 : Address := v10 + sign_extend (m := 64) (0x1b3 : BitVec 12)
  let t12 := writeAdvanced c.base 11 t11 .x14 v11
  have a12 : Active c p s t12 12 := a11.write .x14 v11 (by decide) (by decide)
  have op11 : ClosedSingle c p 11 t11 t12 := by
    apply closedWrite b a11.stable (a11.image im) 11 a11.pc .x14 v11 (by decide)
    intro m regs
    have previous : t11.regs.get? .x14 = some v10 := by carryReg
    exact execute_addi m _ (.Regidx 14) (.Regidx 14) 0x1b3 v10
      (readR14 m _ (readPrepared regs (by decide) previous)) rfl
  refine ⟨t12, ?_, a12, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact (closedEvent load observed).trans ((closedEvent op1 rfl).trans ((closedEvent op2 rfl).trans ((closedEvent op3 rfl).trans ((closedEvent op4 rfl).trans ((closedEvent op5 rfl).trans ((closedEvent op6 rfl).trans ((closedEvent op7 rfl).trans ((closedEvent op8 rfl).trans ((closedEvent op9 rfl).trans ((closedEvent op10 rfl).trans (closedEvent op11 rfl)))))))))))
  · have h0 : t0.regs.get? .x10 = some (atByte c.bytes 0) := by simpa [atByte] using b.initialBytes
    have h1 : t1.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h2 : t2.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h3 : t3.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h4 : t4.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h5 : t5.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h6 : t6.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h7 : t7.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h8 : t8.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h9 : t9.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h10 : t10.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    have h11 : t11.regs.get? .x10 = some (atByte c.bytes 0) := by carryReg
    carryReg
  · have h1 : t1.regs.get? .x11 = some (count) := by carryReg
    have h2 : t2.regs.get? .x11 = some (count) := by carryReg
    have h3 : t3.regs.get? .x11 = some (count) := by carryReg
    have h4 : t4.regs.get? .x11 = some (count) := by carryReg
    have h5 : t5.regs.get? .x11 = some (count) := by carryReg
    have h6 : t6.regs.get? .x11 = some (count) := by carryReg
    have h7 : t7.regs.get? .x11 = some (count) := by carryReg
    have h8 : t8.regs.get? .x11 = some (count) := by carryReg
    have h9 : t9.regs.get? .x11 = some (count) := by carryReg
    have h10 : t10.regs.get? .x11 = some (count) := by carryReg
    have h11 : t11.regs.get? .x11 = some (count) := by carryReg
    carryReg
  · have h0 : t0.regs.get? .x12 = some (c.output) := b.initialOutput
    have h1 : t1.regs.get? .x12 = some (c.output) := by carryReg
    have h2 : t2.regs.get? .x12 = some (c.output) := by carryReg
    have h3 : t3.regs.get? .x12 = some (c.output) := by carryReg
    have h4 : t4.regs.get? .x12 = some (c.output) := by carryReg
    have h5 : t5.regs.get? .x12 = some (c.output) := by carryReg
    have h6 : t6.regs.get? .x12 = some (c.output) := by carryReg
    have h7 : t7.regs.get? .x12 = some (c.output) := by carryReg
    have h8 : t8.regs.get? .x12 = some (c.output) := by carryReg
    have h9 : t9.regs.get? .x12 = some (c.output) := by carryReg
    have h10 : t10.regs.get? .x12 = some (c.output) := by carryReg
    have h11 : t11.regs.get? .x12 = some (c.output) := by carryReg
    carryReg
  · have h9 : t9.regs.get? .x13 = some (offsetBasis) := by
      have computed : v8 = offsetBasis := by decide +kernel
      rw [← computed]
      exact readAdvancedSame c.base 8 t8 .x13 v8 (by decide)
    have h10 : t10.regs.get? .x13 = some (offsetBasis) := by carryReg
    have h11 : t11.regs.get? .x13 = some (offsetBasis) := by carryReg
    carryReg
  · have h12 : t12.regs.get? .x14 = some (prime) := by
      have computed : v11 = prime := by decide +kernel
      rw [← computed]
      exact readAdvancedSame c.base 11 t11 .x14 v11 (by decide)
    exact h12

structure Complete (c : Call) (p : Placement) (s final : Machine) (result : Address) : Prop where
  stable : Stable p s final
  status : final.regs.get? .x10 = some 0#64
  returned : final.regs.get? .PC = some c.stop
  memory : final.mem = (patchWord s (p.physical c.output) result).mem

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
      link next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2.1⟩
  refine ⟨final, (closedEvent zeroStep rfl).trans (closedEvent returnStep rfl),
    stable_branch stableZero c.base 21 c.stop, ?_, read_put _ _ _, rfl⟩
  have state : zeroed.regs.get? .x10 = some 0#64 := by carryReg
  carryReg

private theorem writeResult {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 19) (im : ImageMapped (p.view s) c.base)
    (index : Nat) (result : Address) (out : t.regs.get? .x12 = some c.output)
    (val : t.regs.get? .x13 = some result) :
    ∃ final, Segment c p t [eventAt c (19, index), eventAt c (20, index), eventAt c (21, index)] final ∧
      Complete c p s final result := by
  let v : Address := result
  let w := storedOutput c.base (p.physical c.output) v 19 t
  have store : ClosedSingle c p 19 t w := by
    apply closedOutput b a.stable (a.image im) 19 a.pc (.Regidx 13) (.Regidx 12) 0 rfl c.output
      (BitVec.add_zero _) v
    · intro m regs
      exact readR12 m _ (readPrepared regs (by decide) out)
    · intro m regs
      exact readR13 m _ (readPrepared regs (by decide) val)
  have event : observe c.base (siteAt 19) t = eventAt c (19, index) := by
    change Observation.mk _ _ ((t.regs.get? .x12).map _) = _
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


private theorem doneLoop {c : Call} {p : Placement} {s t : Machine} (b : Boundary c p s)
    (im : ImageMapped (p.view s) c.base) (i : Nat) (inv : LoopInv c p s t i 0) :
    ∃ final, Segment c p t ((loopSites i 0).map (eventAt c)) final ∧
      Complete c p s final (digest c.input) := by
  let next := jumpAdvanced c.base 12 t (sitePC c.base 19)
  have a := inv.active
  have z : t.regs.get? .x11 = some 0#64 := inv.remaining
  have take : ClosedSingle c p 12 t next := by
    simpa [next] using branchZero b a.stable (a.image im) a.pc 0 z
  have active : Active c p s next 19 := a.jump
  have out : next.regs.get? .x12 = some c.output := by have h := inv.out; carryReg
  have all : i = c.input.length := by have h := inv.range; omega
  have acc : next.regs.get? .x13 = some (digest c.input) := by
    have h : t.regs.get? .x13 = some (digest c.input) := by simpa [all, digest] using inv.acc
    carryReg
  obtain ⟨final, tail, complete⟩ := writeResult b active im i (digest c.input) out acc
  exact ⟨final, (closedEvent take rfl).trans tail, complete⟩

private theorem addIndex (addr : Address) (i : Nat) : atByte addr i + 1#64 = atByte addr (i + 1) := by
  simp [atByte, BitVec.ofNat_add, BitVec.add_assoc]

private theorem iteration {c : Call} {p : Placement} {s t : Machine} (b : Boundary c p s)
    (im : ImageMapped (p.view s) c.base) (i n : Nat) (inv : LoopInv c p s t i (n + 1)) :
    ∃ next, Segment c p t (([12, 13, 14, 15, 16, 17, 18] : List (Fin 22)).map
      (fun site => eventAt c (site, i))) next ∧ LoopInv c p s next (i + 1) n := by
  have range := inv.range
  have inside : i < c.input.length := by omega
  have nonzero : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
    intro h
    have values := congrArg BitVec.toNat h
    change (n + 1) % (2 ^ 64) = 0 at values
    rw [Nat.mod_eq_of_lt] at values
    · omega
    · have fit := b.countFit
      omega
  let byte := c.input[i]
  let current := (c.input.take i).foldl mix offsetBasis
  let t13 := fallthrough c.base 12 t
  let t14 := writeAdvanced c.base 13 t13 .x15 (byte.toBitVec.setWidth 64)
  let t15 := writeAdvanced c.base 14 t14 .x13 (current ^^^ byte.toBitVec.setWidth 64)
  let t16 := writeAdvanced c.base 15 t15 .x13 (mix current byte)
  let t17 := writeAdvanced c.base 16 t16 .x10 (atByte c.bytes (i + 1))
  let t18 := writeAdvanced c.base 17 t17 .x11 (BitVec.ofNat 64 n)
  let next := jumpAdvanced c.base 18 t18 (sitePC c.base 12)
  have a12 := inv.active
  have a13 : Active c p s t13 13 := a12.fall (by decide)
  have a14 : Active c p s t14 14 := a13.write .x15 _ (by decide) (by decide)
  have a15 : Active c p s t15 15 := a14.write .x13 _ (by decide) (by decide)
  have a16 : Active c p s t16 16 := a15.write .x13 _ (by decide) (by decide)
  have a17 : Active c p s t17 17 := a16.write .x10 _ (by decide) (by decide)
  have a18 : Active c p s t18 18 := a17.write .x11 _ (by decide) (by decide)
  have nextActive : Active c p s next 12 := a18.jump
  have o12 : ClosedSingle c p 12 t t13 := by
    simpa only [t13, if_neg nonzero] using branchZero b a12.stable (a12.image im) a12.pc _ inv.remaining
  have cursor13 : t13.regs.get? .x10 = some (atByte c.bytes i) := by have h := inv.cursor; carryReg
  have o13 : ClosedSingle c p 13 t13 t14 := by
    have data : mappedBytes (p.view t13) (atByte c.bytes i) 1 = byte.toBitVec := by
      rw [MemStable.view a13.mem, b.byteValue ⟨i, inside⟩]
      rfl
    apply closedLoadByte b a13.stable (a13.image im) 13 a13.pc (.Regidx 10) (.Regidx 15) .x15 (by decide) rfl
      (atByte c.bytes i) (.byte ⟨i, inside⟩) byte.toBitVec data _
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) cursor13)
    · intro m
      rfl
  have event13 : observe c.base (siteAt 13) t13 = eventAt c (13, i) := by
    change Observation.mk _ _ ((t13.regs.get? .x10).map _) = _
    rw [cursor13]
    rfl
  have o14 : ClosedSingle c p 14 t14 t15 := by
    apply closedWrite b a14.stable (a14.image im) 14 a14.pc .x13 _ (by decide)
    intro m regs
    have a : t.regs.get? .x13 = some current := inv.acc
    have h : t13.regs.get? .x13 = some current := by carryReg
    have old : t14.regs.get? .x13 = some current := by carryReg
    have value : t14.regs.get? .x15 = some (byte.toBitVec.setWidth 64) := by carryReg
    exact executeXor m _ (.Regidx 15) (.Regidx 13) (.Regidx 13) _ _
      (readR13 m _ (readPrepared regs (by decide) old))
      (readR15 m _ (readPrepared regs (by decide) value)) rfl
  have o15 : ClosedSingle c p 15 t15 t16 := by
    apply closedWrite b a15.stable (a15.image im) 15 a15.pc .x13 _ (by decide)
    intro m regs
    have lhs : t15.regs.get? .x13 = some (current ^^^ byte.toBitVec.setWidth 64) := by carryReg
    have h12 := inv.factor
    have h13 : t13.regs.get? .x14 = some prime := by carryReg
    have h14 : t14.regs.get? .x14 = some prime := by carryReg
    have rhs : t15.regs.get? .x14 = some prime := by carryReg
    exact execute_multiply m (.Regidx 13) (.Regidx 14) (.Regidx 13) _ _ _
      (readR13 m _ (readPrepared regs (by decide) lhs))
      (readR14 m _ (readPrepared regs (by decide) rhs)) rfl
  have o16 : ClosedSingle c p 16 t16 t17 := by
    apply closedWrite b a16.stable (a16.image im) 16 a16.pc .x10 _ (by decide)
    intro m regs
    have h14 : t14.regs.get? .x10 = some (atByte c.bytes i) := by carryReg
    have h15 : t15.regs.get? .x10 = some (atByte c.bytes i) := by carryReg
    have old : t16.regs.get? .x10 = some (atByte c.bytes i) := by carryReg
    apply execute_addi m _ (.Regidx 10) (.Regidx 10) 1 _
      (readR10 m _ (readPrepared regs (by decide) old))
    change (wX_bits (.Regidx 10) (atByte c.bytes i + 1#64)).run m = _
    rw [addIndex]
    rfl
  have o17 : ClosedSingle c p 17 t17 t18 := by
    apply closedWrite b a17.stable (a17.image im) 17 a17.pc .x11 _ (by decide)
    intro m regs
    have h12 := inv.remaining
    have h13 : t13.regs.get? .x11 = some (BitVec.ofNat 64 (n + 1)) := by carryReg
    have h14 : t14.regs.get? .x11 = some (BitVec.ofNat 64 (n + 1)) := by carryReg
    have h15 : t15.regs.get? .x11 = some (BitVec.ofNat 64 (n + 1)) := by carryReg
    have h16 : t16.regs.get? .x11 = some (BitVec.ofNat 64 (n + 1)) := by carryReg
    have old : t17.regs.get? .x11 = some (BitVec.ofNat 64 (n + 1)) := by carryReg
    apply execute_addi m _ (.Regidx 11) (.Regidx 11) (-1) _
      (readR11 m _ (readPrepared regs (by decide) old))
    change (wX_bits (.Regidx 11) (BitVec.ofNat 64 (n + 1) + -1#64)).run m = _
    rw [BitVec.ofNat_add, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
    rfl
  have o18 : ClosedSingle c p 18 t18 next :=
    jumpRelative b a18.stable (a18.image im) 18 12 a18.pc (-16) rfl (by decide) (by decide)
  refine ⟨next, ?_, nextActive, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact (closedEvent o12 rfl).trans ((closedEvent o13 event13).trans
      ((closedEvent o14 rfl).trans ((closedEvent o15 rfl).trans ((closedEvent o16 rfl).trans
      ((closedEvent o17 rfl).trans (closedEvent o18 rfl))))))
  · have h17 : t17.regs.get? .x10 = some (atByte c.bytes (i + 1)) := by carryReg
    have h18 : t18.regs.get? .x10 = some (atByte c.bytes (i + 1)) := by carryReg
    carryReg
  · have h18 : t18.regs.get? .x11 = some (BitVec.ofNat 64 n) := by carryReg
    carryReg
  · have h12 := inv.out
    have h13 : t13.regs.get? .x12 = some c.output := by carryReg
    have h14 : t14.regs.get? .x12 = some c.output := by carryReg
    have h15 : t15.regs.get? .x12 = some c.output := by carryReg
    have h16 : t16.regs.get? .x12 = some c.output := by carryReg
    have h17 : t17.regs.get? .x12 = some c.output := by carryReg
    have h18 : t18.regs.get? .x12 = some c.output := by carryReg
    carryReg
  · rw [List.take_succ_eq_append_getElem inside, List.foldl_append]
    change next.regs.get? .x13 = some (mix current byte)
    have h16 : t16.regs.get? .x13 = some (mix current byte) := by carryReg
    have h17 : t17.regs.get? .x13 = some (mix current byte) := by carryReg
    have h18 : t18.regs.get? .x13 = some (mix current byte) := by carryReg
    carryReg
  · have h12 := inv.factor
    have h13 : t13.regs.get? .x14 = some prime := by carryReg
    have h14 : t14.regs.get? .x14 = some prime := by carryReg
    have h15 : t15.regs.get? .x14 = some prime := by carryReg
    have h16 : t16.regs.get? .x14 = some prime := by carryReg
    have h17 : t17.regs.get? .x14 = some prime := by carryReg
    have h18 : t18.regs.get? .x14 = some prime := by carryReg
    carryReg

private theorem loop {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) (n i : Nat) (t : Machine)
    (inv : LoopInv c p s t i n) :
    ∃ final, Segment c p t ((loopSites i n).map (eventAt c)) final ∧
      Complete c p s final (digest c.input) := by
  induction n generalizing i t with
  | zero => exact doneLoop b im i inv
  | succ n ih =>
    obtain ⟨next, one, inv'⟩ := iteration b im i n inv
    obtain ⟨final, rest, complete⟩ := ih (i + 1) next inv'
    exact ⟨final, by simpa only [loopSites, List.map_append, List.map_map, Function.comp_def] using one.trans rest,
      complete⟩

theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (callTrace c) final ∧
      Complete c p s final (digest c.input) := by
  obtain ⟨next, start, inv⟩ := init b im
  obtain ⟨final, rest, complete⟩ := loop b im c.input.length 0 next inv
  exact ⟨final, by simpa only [callTrace, List.map_append, List.map_map, Function.comp_def] using
    (start.trans rest).close complete.returned, complete⟩


end Libp2p.Hash.RISCV64
