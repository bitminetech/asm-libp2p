import Proofs.ShellAddressRISCV64Validate

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellSockaddr.RISCV64 (readX7 readX28)
set_option maxHeartbeats 2500000

structure Fields (p : Placement) (s : Machine) (base input output length : Address)
    (t : Machine) (family lo hi : Address) : Prop where
  ready : Ready p s base input output length 26 t
  familyReg : t.regs.get? .x5 = some family
  lowReg : t.regs.get? .x7 = some lo
  highReg : t.regs.get? .x28 = some hi

theorem prepare4 {p : Placement} {s t : Machine} {base input output length stop lo : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base)
    (ready : Ready p s base input output length 22 t) (low : t.regs.get? .x7 = some lo) :
    ∃ u, Prefix p s base input output length stop [22,23,24] t u ∧
      Fields p s base input output length u 4 lo 0 ∧ u.mem = t.mem := by
  let t1 := writeAdvanced base 22 t .x28 0
  let t2 := writeAdvanced base 23 t1 .x5 4
  let u := selected base 24 t2 (sitePC base 26) true
  have one := closedImmediate b ready.1 22 ready.2 .x28 (.Regidx 28) 0 0 (by decide) rfl (fun _ => rfl)
  have h1 := writeLive b ready.1 image 22 .x28 0 rfl (by decide)
  have two := closedImmediate b h1 23 (next_written base 22 23 t .x28 0 rfl)
    .x5 (.Regidx 5) 4 4 (by decide) rfl (fun _ => rfl)
  have h2 := writeLive b h1 image 23 .x5 4 rfl (by decide)
  have three := closedJump b h2 24 26 (next_written base 23 24 t1 .x5 4 rfl) 4 rfl
    (by change base + _ + _ = base + _; rw [BitVec.add_assoc]; rfl) (by decide)
  refine ⟨u, single_cons ready.1 one (single_cons h1 two (single_cons h2 three Prefix.nil)), ?_, rfl⟩
  refine ⟨⟨selectLive b h2 image 24 (sitePC base 26) true, selectPC base 24 t2 (sitePC base 26) true⟩, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [u, t2, t1, selectReg, writeAdvanced, finishAt, prepared,
    read_put_other, read_put, low]

theorem prepare6 {p : Placement} {s t : Machine} {base input output length stop lo hi : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base)
    (ready : Ready p s base input output length 25 t)
    (low : t.regs.get? .x7 = some lo) (high : t.regs.get? .x28 = some hi) :
    ∃ u, Prefix p s base input output length stop [25] t u ∧
      Fields p s base input output length u 6 lo hi ∧ u.mem = t.mem := by
  let u := writeAdvanced base 25 t .x5 6
  have one := closedImmediate b ready.1 25 ready.2 .x5 (.Regidx 5) 6 6 (by decide) rfl (fun _ => rfl)
  have h := writeLive b ready.1 image 25 .x5 6 rfl (by decide)
  refine ⟨u, single_cons ready.1 one Prefix.nil, ⟨⟨h, next_written base 25 26 t .x5 6 rfl⟩, ?_, ?_, ?_⟩, rfl⟩
  all_goals simp (disch := decide) only [u, writeAdvanced, finishAt, prepared, read_put_other, read_put, low, high]

theorem ipv4Fields {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base)
    (ready : Ready p s base input output length 21 t)
    (extent : (value p s input length).extent = 16) :
    ∃ u, Prefix p s base input output length stop [21,22,23,24] t u ∧
      Fields p s base input output length u 4 ((value p s input length).ipv4.setWidth 64) 0 ∧ u.mem = t.mem := by
  let ip := (value p s input length).ipv4.setWidth 64
  let t1 := writeAdvanced base 21 t .x7 ip
  have fit : 4 + 4 ≤ nativeExtent p s length := by
    change 8 ≤ (value p s input length).extent.toNat
    rw [extent]
    decide
  have one : ClosedSingle p s base input output length stop 21 t t1 :=
    closedLoad b ready.1 21 ready.2 4 4 (.inr (.inl rfl)) fit (by decide) rfl (.Regidx 7) .x7
      (by decide) rfl rfl (fun _ _ => rfl)
  have h := writeLive b ready.1 image 21 .x7 ip rfl (by decide)
  have low : t1.regs.get? .x7 = some ip := by
    simp (disch := decide) only [t1, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  obtain ⟨u, tail, fields, same⟩ := prepare4 (stop := stop) b image
    ⟨h, next_written base 21 22 t .x7 ip rfl⟩ low
  exact ⟨u, single_cons ready.1 one tail, fields, same⟩

theorem executeShift (left : Bool) (shift : BitVec 6) (s t : Machine) (src dst : regidx) (word : Address)
    (operand : shift = 4 ∨ shift = 8 ∨ shift = 32)
    (rd : (rX_bits src).run s = .ok word s)
    (wr : (wX_bits dst (if left then word <<< shift.toNat else word >>> shift.toNat)).run s = .ok () t) :
    (execute_SHIFTIOP shift src dst (if left then .SLLI else .SRLI)).run s =
      .ok (.Retire_Success ()) t := by
  rcases operand with rfl | rfl | rfl <;> cases left <;> simp only [if_true, Bool.false_eq_true, if_false, execute_SHIFTIOP, run_bind, run_pure, RETIRE_SUCCESS, rd] at wr ⊢
  all_goals erw [wr]

theorem closedShift {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (h : Live p s t base input output length)
    (i : Fin 40) (pc : t.regs.get? .PC = some (sitePC base i)) (left : Bool) (shift : BitVec 6)
    (src dst : regidx) (r : Register) (word : Address) (result : RegisterType r)
    (notNext : .nextPC ≠ r) (operand : shift = 4 ∨ shift = 8 ∨ shift = 32)
    (inst : (siteAt i).scalar = .SHIFTIOP (shift,src,dst,if left then .SLLI else .SRLI))
    (reader : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok word u)
    (setter : ∀ u : Machine, (wX_bits dst (if left then word <<< shift.toNat else word >>> shift.toNat)).run u =
      .ok () (put u r result)) :
    ClosedSingle p s base input output length stop i t (writeAdvanced base i t r result) := by
  apply closed_write b h.stable h.image i pc r result notNext
  intro u regs
  rw [inst]
  exact executeShift left shift u _ _ _ word operand (reader u regs) (setter u)

end Libp2p.ShellAddress.RISCV64
