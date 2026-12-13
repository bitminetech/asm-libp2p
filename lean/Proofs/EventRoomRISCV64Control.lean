import Proofs.EventRoomRISCV64Support
import Proofs.VarintLengthRISCV64

namespace Libp2p.EventRoom.RISCV64
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr aligned_offset)
open Libp2p.ShellSize.RISCV64 (executeScalar execute_addi execute_lui)

inductive Segment (c : Call) (p : Placement) : Machine → List Observation → Machine → Prop
  | done (s) : Segment c p s [] s
  | next {s t f : Machine} {event : Observation} {rest : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
        Step c.base c.stop event (VarintLength.RISCV64.applyPeerWrites s writes)
          (VarintLength.RISCV64.applyPeerWrites t writes))
      (tail : Segment c p t rest f) :
      Segment c p s (event :: rest) f

theorem Segment.trans {c : Call} {p : Placement} {s t f : Machine} {a b : List Observation}
    (front : Segment c p s a t) (rest : Segment c p t b f) : Segment c p s (a ++ b) f := by
  induction front with
  | done => exact rest
  | next step _ ih => exact .next step (ih rest)

theorem Segment.close {c : Call} {p : Placement} {s t : Machine} {a : List Observation}
    (front : Segment c p s a t) (returned : t.regs.get? .PC = some c.stop) :
    ClosedExecution c.base c.stop (PeerSafe c p) s a t := by
  induction front with
  | done => exact .done _ returned
  | next step _ ih => exact .next step (ih returned)

theorem closedEvent {c : Call} {p : Placement} {s t : Machine} {site : Fin 39}
    (step : ClosedSingle c p site s t) (observed : observe c.base (siteAt site) s = eventAt c site) :
    Segment c p s [eventAt c site] t := by
  rw [← observed]
  exact .next step (.done t)

theorem pc_after {base : Address} (i j : Fin 39) (t : Machine)
    (r : Register) (v : RegisterType r)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

theorem fallAfter {base : Address} (i j : Fin 39) (t : Machine)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (fallthrough base i t).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

theorem readFall (base : Address) (i : Fin 39) (t : Machine)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (fallthrough base i t).regs.get? r = t.regs.get? r := by
  simp only [fallthrough, prepared, read_put_other _ _ _ _ (Ne.symm pc),
    read_put_other _ _ _ _ (Ne.symm next)]

theorem readR10 (m : Machine) (value : Address) (known : m.regs.get? .x10 = some value) :
    (rX_bits (.Regidx 10)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
    exact run_read m .x10 _ known

theorem readR11 (m : Machine) (value : Address) (known : m.regs.get? .x11 = some value) :
    (rX_bits (.Regidx 11)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
    exact run_read m .x11 _ known

theorem readR12 (m : Machine) (value : Address) (known : m.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
    exact run_read m .x12 _ known

theorem readR13 (m : Machine) (value : Address) (known : m.regs.get? .x13 = some value) :
    (rX_bits (.Regidx 13)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
    exact run_read m .x13 _ known

theorem readR14 (m : Machine) (value : Address) (known : m.regs.get? .x14 = some value) :
    (rX_bits (.Regidx 14)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
    exact run_read m .x14 _ known

theorem readR15 (m : Machine) (value : Address) (known : m.regs.get? .x15 = some value) :
    (rX_bits (.Regidx 15)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
    exact run_read m .x15 _ known

theorem readR16 (m : Machine) (value : Address) (known : m.regs.get? .x16 = some value) :
    (rX_bits (.Regidx 16)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x16 _ known] <;>
    exact run_read m .x16 _ known

theorem readR17 (m : Machine) (value : Address) (known : m.regs.get? .x17 = some value) :
    (rX_bits (.Regidx 17)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x17 _ known] <;>
    exact run_read m .x17 _ known

theorem readPrepared {base : Address} {m t : Machine} {i : Fin 39} {r : Register}
    {value : RegisterType r} (regs : m.regs = (prepared base i t).regs)
    (different : r ≠ .nextPC) (previous : t.regs.get? r = some value) :
    m.regs.get? r = some value := by
  rw [regs, prepared, read_put_other _ _ _ _ different]
  exact previous

theorem relTarget (base : Address) (i j : Fin 39) (delta : Address)
    (same : BitVec.ofNat 64 (siteAt i).offset + delta = BitVec.ofNat 64 (siteAt j).offset) :
    sitePC base i + delta = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc, same]

theorem destEven {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (i : Fin 39) (even : (siteAt i).offset % 2 = 0) :
    Sail.BitVec.access (sitePC c.base i) 0 = 0#1 :=
  aligned_offset c.base b.even _ even

theorem jumpRelative {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (im : ImageMapped (p.view t) c.base)
    (i j : Fin 39) (pc : t.regs.get? .PC = some (sitePC c.base i)) (delta : BitVec 21)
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

structure Active (c : Call) (p : Placement) (s t : Machine) (i : Fin 39) : Prop where
  stable : Stable p s t
  mem : t.mem = s.mem
  pc : t.regs.get? .PC = some (sitePC c.base i)

theorem Active.image {c : Call} {p : Placement} {s t : Machine} {i : Fin 39}
    (a : Active c p s t i) (im : ImageMapped (p.view s) c.base) : ImageMapped (p.view t) c.base :=
  MemStable.image a.mem im

theorem Active.write {c : Call} {p : Placement} {s t : Machine} {i j : Fin 39}
    (a : Active c p s t i) (r : Register) (v : RegisterType r) (vol : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active c p s (writeAdvanced c.base i t r v) j :=
  ⟨stable_write a.stable c.base i r v vol, a.mem, pc_after i j t r v adjacent⟩

theorem Active.jump {c : Call} {p : Placement} {s t : Machine} {i j : Fin 39}
    (a : Active c p s t i) :
    Active c p s (jumpAdvanced c.base i t (sitePC c.base j)) j :=
  ⟨stable_branch a.stable c.base i _, a.mem, read_put _ _ _⟩

theorem Active.fall {c : Call} {p : Placement} {s t : Machine} {i j : Fin 39}
    (a : Active c p s t i) (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active c p s (fallthrough c.base i t) j :=
  ⟨stable_fallthrough a.stable c.base i, a.mem, fallAfter i j t adjacent⟩

macro "carryReg" : tactic =>
  `(tactic| first
    | rw [readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)]; assumption
    | rw [readJumped _ _ _ _ _ (by decide) (by decide)]; assumption
    | rw [readFall _ _ _ _ (by decide) (by decide)]; assumption
    | exact readAdvancedSame _ _ _ _ _ (by decide))

theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem permit_jump (s : Machine) (target : BitVec 64)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [jump_to, ext_control_check_pc, aligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true, ExceptT.run_bind,
    ExceptT.run_pure, ExceptT.run_lift, run_map, run_bind, run_pure, next, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

theorem shift_left (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x <<< amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_left x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x <<< amount.toNat := by
    change x <<< (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

def takeBranch (equal : Bool) (a z : Address) : Prop := if equal then a = z else a ≠ z

private instance (equal : Bool) (a z : Address) : Decidable (takeBranch equal a z) := by
  cases equal <;> unfold takeBranch <;> infer_instance

theorem execute_branch (s : Machine) (pc a z : Address) (disp : BitVec 13)
    (target : Address) (equal : Bool)
    (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits (.Regidx 13)).run s = .ok a s)
    (rightRead : (rX_bits (.Regidx 14)).run s = .ok z s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp (.Regidx 14) (.Regidx 13) (if equal then .BEQ else .BNE)).run s =
      .ok (.Retire_Success ()) (if takeBranch equal a z then put s .nextPC target else s) := by
  change (rX_bits (.Regidx 13#5)).run s = .ok a s at leftRead
  change (rX_bits (.Regidx 14#5)).run s = .ok z s at rightRead
  have branch := permit_jump s target aligned compressed
  cases equal <;> by_cases take : a = z <;>
    simp [execute_BTYPE, takeBranch, run_bind, run_pure, run_read s .PC pc atPC, leftRead,
      rightRead, RETIRE_SUCCESS, take, destination, branch]

theorem closedCompare {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (i j : Fin 39) (active : Active c p s t i) (delta : BitVec 13) (equal : Bool)
    (shape : (siteAt i).scalar = .BTYPE (delta, .Regidx 14, .Regidx 13, if equal then .BEQ else .BNE))
    (same : BitVec.ofNat 64 (siteAt i).offset + sign_extend (m := 64) delta =
      BitVec.ofNat 64 (siteAt j).offset)
    (even : (siteAt j).offset % 2 = 0) (constant : Address)
    (kindReg : t.regs.get? .x13 = some c.kind) (immReg : t.regs.get? .x14 = some constant) :
    ClosedSingle c p i t (if takeBranch equal c.kind constant then jumpAdvanced c.base i t (sitePC c.base j)
      else fallthrough c.base i t) := by
  have effect (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base i t).regs) :
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ())
        (if takeBranch equal c.kind constant then put m .nextPC (sitePC c.base j) else m) := by
    rw [shape]
    have h (flag : Bool) := execute_branch m _ _ _ delta _ flag (readPrepared regs (by decide) active.pc)
      (readR13 m _ (readPrepared regs (by decide) kindReg))
      (readR14 m _ (readPrepared regs (by decide) immReg))
      (relTarget c.base i j _ same) (destEven b j even) (b.profile m st).1
    cases equal
    · exact h false
    · exact h true
  by_cases take : takeBranch equal c.kind constant
  · rw [if_pos take]
    exact closedJump b active.stable (active.image im) i active.pc _
      (fun m st regs => by simpa only [if_pos take] using effect m st regs)
  · rw [if_neg take]
    exact closedFall b active.stable (active.image im) i active.pc
      (fun m st regs => by simpa only [if_neg take] using effect m st regs)


theorem literal {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) (i : Fin 39)
    (a : Active c p s t i) (dst : regidx) (r : Register) (vol : .nextPC ≠ r) (imm : BitVec 12)
    (shape : (siteAt i).scalar = .ITYPE (imm, .Regidx 0, dst, .ADDI))
    (v : Address) (bits : sign_extend (m := 64) imm = v) (word : RegisterType r)
    (write : ∀ m : Machine, (wX_bits dst v).run m = .ok () (put m r word)) :
    ClosedSingle c p i t (writeAdvanced c.base i t r word) := by
  apply closedWrite b a.stable (a.image im) i a.pc r word vol
  intro m _
  rw [shape]
  apply execute_addi m _ _ dst imm (0#64) rfl
  rw [BitVec.zero_add, bits]
  exact write m

end Libp2p.EventRoom.RISCV64
