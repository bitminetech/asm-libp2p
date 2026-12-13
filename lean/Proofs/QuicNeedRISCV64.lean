import Proofs.QuicNeedRISCV64Support
import Proofs.VarintLengthRISCV64

namespace Libp2p.QuicNeed.RISCV64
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

private theorem closedEvent {c : Call} {p : Placement} {s t : Machine} {site : Fin 27} 
    (step : ClosedSingle c p site s t) (observed : observe c.base (siteAt site) s = eventAt c site) :
    Segment c p s [eventAt c site] t := by
  rw [← observed]
  exact .next step (.done t)

private theorem pc_after {base : Address} (i j : Fin 27) (t : Machine)
    (r : Register) (v : RegisterType r)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

private theorem fallAfter {base : Address} (i j : Fin 27) (t : Machine)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (fallthrough base i t).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

private theorem readFall (base : Address) (i : Fin 27) (t : Machine)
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

private theorem readR5 (m : Machine) (value : Address) (known : m.regs.get? .x5 = some value) :
    (rX_bits (.Regidx 5)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x5 _ known] <;>
    exact run_read m .x5 _ known

private theorem readPrepared {base : Address} {m t : Machine} {i : Fin 27} {r : Register}
    {value : RegisterType r} (regs : m.regs = (prepared base i t).regs)
    (different : r ≠ .nextPC) (previous : t.regs.get? r = some value) :
    m.regs.get? r = some value := by
  rw [regs, prepared, read_put_other _ _ _ _ different]
  exact previous

private theorem relTarget (base : Address) (i j : Fin 27) (delta : Address)
    (same : BitVec.ofNat 64 (siteAt i).offset + delta = BitVec.ofNat 64 (siteAt j).offset) :
    sitePC base i + delta = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc, same]

private theorem destEven {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (i : Fin 27) (even : (siteAt i).offset % 2 = 0) :
    Sail.BitVec.access (sitePC c.base i) 0 = 0#1 :=
  aligned_offset c.base b.even _ even

private theorem jumpRelative {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (im : ImageMapped (p.view t) c.base)
    (i j : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i)) (delta : BitVec 21)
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

structure Active (c : Call) (p : Placement) (s t : Machine) (i : Fin 27) : Prop where
  stable : Stable p s t
  mem : t.mem = s.mem
  pc : t.regs.get? .PC = some (sitePC c.base i)

private theorem Active.image {c : Call} {p : Placement} {s t : Machine} {i : Fin 27}
    (a : Active c p s t i) (im : ImageMapped (p.view s) c.base) : ImageMapped (p.view t) c.base :=
  MemStable.image a.mem im

private theorem Active.write {c : Call} {p : Placement} {s t : Machine} {i j : Fin 27}
    (a : Active c p s t i) (r : Register) (v : RegisterType r) (vol : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active c p s (writeAdvanced c.base i t r v) j :=
  ⟨stable_write a.stable c.base i r v vol, a.mem, pc_after i j t r v adjacent⟩

private theorem Active.jump {c : Call} {p : Placement} {s t : Machine} {i j : Fin 27}
    (a : Active c p s t i) :
    Active c p s (jumpAdvanced c.base i t (sitePC c.base j)) j :=
  ⟨stable_branch a.stable c.base i _, a.mem, read_put _ _ _⟩

private theorem Active.fall {c : Call} {p : Placement} {s t : Machine} {i j : Fin 27}
    (a : Active c p s t i) (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active c p s (fallthrough c.base i t) j :=
  ⟨stable_fallthrough a.stable c.base i, a.mem, fallAfter i j t adjacent⟩

macro "carryReg" : tactic =>
  `(tactic| first
    | rw [readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)]; assumption
    | rw [readJumped _ _ _ _ _ (by decide) (by decide)]; assumption
    | rw [readFall _ _ _ _ (by decide) (by decide)]; assumption
    | exact readAdvancedSame _ _ _ _ _ (by decide))

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem permit_jump (s : Machine) (target : BitVec 64)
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

private theorem shift_left (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x <<< amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_left x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x <<< amount.toNat := by
    change x <<< (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

private def takeBranch (equal : Bool) (a z : Address) : Prop := if equal then a = z else a ≠ z

private instance (equal : Bool) (a z : Address) : Decidable (takeBranch equal a z) := by
  cases equal <;> unfold takeBranch <;> infer_instance

private theorem execute_branch (s : Machine) (pc a z : Address) (disp : BitVec 13)
    (target : Address) (equal : Bool)
    (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits (.Regidx 5)).run s = .ok a s)
    (rightRead : (rX_bits (.Regidx 12)).run s = .ok z s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp (.Regidx 12) (.Regidx 5) (if equal then .BEQ else .BNE)).run s =
      .ok (.Retire_Success ()) (if takeBranch equal a z then put s .nextPC target else s) := by
  change (rX_bits (.Regidx 5#5)).run s = .ok a s at leftRead
  change (rX_bits (.Regidx 12#5)).run s = .ok z s at rightRead
  have branch := permit_jump s target aligned compressed
  cases equal <;> by_cases take : a = z <;>
    simp [execute_BTYPE, takeBranch, run_bind, run_pure, run_read s .PC pc atPC, leftRead,
      rightRead, RETIRE_SUCCESS, take, destination, branch]

private theorem closedCompare {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (i j : Fin 27) (active : Active c p s t i) (delta : BitVec 13) (equal : Bool)
    (shape : (siteAt i).scalar = .BTYPE (delta, .Regidx 12, .Regidx 5, if equal then .BEQ else .BNE))
    (same : BitVec.ofNat 64 (siteAt i).offset + sign_extend (m := 64) delta =
      BitVec.ofNat 64 (siteAt j).offset)
    (even : (siteAt j).offset % 2 = 0) (constant : Address)
    (kindReg : t.regs.get? .x5 = some c.kind) (immReg : t.regs.get? .x12 = some constant) :
    ClosedSingle c p i t (if takeBranch equal c.kind constant then jumpAdvanced c.base i t (sitePC c.base j)
      else fallthrough c.base i t) := by
  have effect (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base i t).regs) :
      (executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ())
        (if takeBranch equal c.kind constant then put m .nextPC (sitePC c.base j) else m) := by
    rw [shape]
    have h (flag : Bool) := execute_branch m _ _ _ delta _ flag (readPrepared regs (by decide) active.pc)
      (readR5 m _ (readPrepared regs (by decide) kindReg))
      (readR12 m _ (readPrepared regs (by decide) immReg))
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


private theorem startKind {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s)
    (im : ImageMapped (p.view s) c.base) :
    Segment c p s [eventAt c 0] (writeAdvanced c.base 0 s .x5 c.kind) ∧
    Active c p s (writeAdvanced c.base 0 s .x5 c.kind) 1 := by
  have a : Active c p s s 0 := ⟨Stable.refl p s, rfl, by simpa [sitePC, siteAt, sites] using b.initialPC⟩
  have step : ClosedSingle c p 0 s (writeAdvanced c.base 0 s .x5 c.kind) := by
    apply closedLoad b a.stable im 0 a.pc 8 (.Regidx 10) (.Regidx 5) .x5 (by decide)
      rfl c.input (c.input + 8) rfl
      ⟨rfl, 8, by decide, rfl, b.valid.headerFits⟩ c.kind b.kindValue c.kind
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) b.initialInput)
    · intro m
      rfl
  refine ⟨closedEvent step ?_, a.write .x5 c.kind rfl (by decide)⟩
  change Observation.mk _ _ ((s.regs.get? .x10).map _) = _
  rw [b.initialInput]
  rfl

private theorem readSized {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 3) (ptr : t.regs.get? .x10 = some c.input) :
    Segment c p t [eventAt c 3] (writeAdvanced c.base 3 t .x10 c.size) := by
  have data : mappedBytes (p.view t) c.input 8 = c.size := by
    rw [MemStable.view a.mem]
    exact b.sizeValue
  have step : ClosedSingle c p 3 t (writeAdvanced c.base 3 t .x10 c.size) := by
    apply closedLoad b a.stable (a.image im) 3 a.pc 0 (.Regidx 10) (.Regidx 10) .x10 (by decide)
      rfl c.input c.input (BitVec.add_zero _)
      ⟨rfl, 0, by decide, (BitVec.add_zero _).symm, by have h := b.valid.headerFits; omega⟩
      c.size data c.size
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) ptr)
    · intro m
      rfl
  refine closedEvent step ?_
  change Observation.mk _ _ ((t.regs.get? .x10).map _) = _
  rw [ptr]
  rfl

private theorem readCount {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 7) (ptr : t.regs.get? .x10 = some c.input) (kind : c.kind = 7) :
    Segment c p t [eventAt c 7] (writeAdvanced c.base 7 t .x12 c.count) := by
  have data : mappedBytes (p.view t) (c.input + 24) 8 = c.count := by
    rw [MemStable.view a.mem]
    exact b.streamCount kind
  have valid : Valid c.available 7 c.size.toNat c.count.toNat := by simpa [kind] using b.valid
  have step : ClosedSingle c p 7 t (writeAdvanced c.base 7 t .x12 c.count) := by
    apply closedLoad b a.stable (a.image im) 7 a.pc 24 (.Regidx 10) (.Regidx 12) .x12 (by decide)
      rfl c.input (c.input + 24) rfl
      ⟨rfl, 24, by decide, rfl, Nat.le_trans (Nat.le_add_right _ _) valid.streamPayloadFits⟩
      c.count data c.count
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) ptr)
    · intro m
      rfl
  refine closedEvent step ?_
  change Observation.mk _ _ ((t.regs.get? .x10).map _) = _
  rw [ptr]
  rfl

private theorem literal {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) (i : Fin 27)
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

private theorem streamBits {c : Call} (kind : c.kind = 7)
    : (c.count <<< (4 : Nat)) + 64 = BitVec.ofNat 64 (bytesNeeded c.kind.toNat c.size.toNat c.count.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  simp [kind, bytesNeeded]
  rw [Nat.shiftLeft_eq, show c.count.toNat * 2 ^ 4 + 64 = 64 + 16 * c.count.toNat by omega]

private theorem lastTwo {c : Call} {p : Placement} {s t : Machine} (b : Boundary c p s)
    (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 25)) :
    ∃ final, Segment c p t [eventAt c 25, eventAt c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.regs.get? .PC = some c.stop ∧ final.mem = t.mem := by
  let zeroed := writeAdvanced c.base 25 t .x10 0#64
  have zeroStep : ClosedSingle c p 25 t zeroed := by
    apply closedWrite b stable loaded 25 pc .x10 0 (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  have stableZero := stable_write stable c.base 25 .x10 0 (by decide)
  have imageZero : ImageMapped (p.view zeroed) c.base := imageAfterWrite 25 .x10 0 loaded
  have pc21 : zeroed.regs.get? .PC = some (sitePC c.base 26) := pc_after 25 26 t .x10 0 (by decide)
  let final := jumpAdvanced c.base 26 zeroed c.stop
  have returnStep : ClosedSingle c p 26 zeroed final := by
    apply closedJump b stableZero imageZero 26 pc21 c.stop
    intro m stablePrepared regs
    have link := (stablePrepared.1.registers .x1 rfl).trans b.initialReturn
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 26) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 26)
      link next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2⟩
  refine ⟨final, (closedEvent zeroStep rfl).trans (closedEvent returnStep rfl),
    stable_branch stableZero c.base 26 c.stop, ?_, read_put _ _ _, rfl⟩
  have state : zeroed.regs.get? .x10 = some 0#64 := by carryReg
  carryReg

private theorem writeResult {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 24) (im : ImageMapped (p.view s) c.base)
    (v : Address) (out : t.regs.get? .x11 = some c.output)
    (val : t.regs.get? .x10 = some v) :
    ∃ final, Segment c p t [eventAt c 24, eventAt c 25, eventAt c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.regs.get? .PC = some c.stop ∧ final.mem = (patchWord s (p.physical c.output) v).mem := by
  let w := storedOutput c.base (p.physical c.output) v 24 t
  have store : ClosedSingle c p 24 t w := by
    apply closedOutput b a.stable (a.image im) 24 a.pc (.Regidx 10) (.Regidx 11) 0 rfl c.output
      (BitVec.add_zero _) v
    · intro m regs
      exact readR11 m _ (readPrepared regs (by decide) out)
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) val)
  have event : observe c.base (siteAt 24) t = eventAt c 24 := by
    change Observation.mk _ _ ((t.regs.get? .x11).map _) = _
    rw [out]
    rfl
  have stableOut : Stable p s w := (stable_patch_output b (a.stable.put .nextPC _ rfl) v).put .PC _ rfl
  have imOut : ImageMapped (p.view w) c.base := image_patched_output b (a.image im) v
  have pc20 : w.regs.get? .PC = some (sitePC c.base 25) := by
    rw [← next_pc c.base 24 25 (by decide)]
    exact read_put _ _ _
  obtain ⟨final, rest, fs, status, returned, memory⟩ := lastTwo b stableOut imOut pc20
  refine ⟨final, (closedEvent store event).trans rest, fs, status, returned, ?_⟩
  rw [memory]
  exact patchWord_mem_congr _ _ _ _ a.mem

private theorem path_send {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (tag1 : c.kind = 1) :
    ∃ final, Segment c p s [eventAt c 0, eventAt c 1, eventAt c 2, eventAt c 3, eventAt c 4, eventAt c 24, eventAt c 25, eventAt c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.regs.get? .PC = some c.stop ∧
      final.mem = (patchWord s (p.physical c.output) (c.size)).mem := by
  let t1 := writeAdvanced c.base 0 s .x5 c.kind
  obtain ⟨e0, a1⟩ := startKind b im
  have k1 : t1.regs.get? .x5 = some c.kind := readAdvancedSame _ _ _ _ _ (by decide)
  have in1 : t1.regs.get? .x10 = some c.input := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans b.initialInput
  let t2 := writeAdvanced c.base 1 t1 .x12 1#64
  have e1 : Segment c p t1 [eventAt c 1] t2 :=
    closedEvent (literal b im 1 a1 (.Regidx 12) .x12 (by decide) 1 rfl 1 rfl 1 (fun _ => rfl)) rfl
  have a2 : Active c p s t2 2 := a1.write .x12 1#64 rfl (by decide)
  have k2 : t2.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k1
  have w2 : t2.regs.get? .x12 = some (1#64) := readAdvancedSame _ _ _ _ _ (by decide)
  have in2 : t2.regs.get? .x10 = some (c.input) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans in1
  let t3 := fallthrough c.base 2 t2
  have e2 : Segment c p t2 [eventAt c 2] t3 := by
    have one := closedCompare b im 2 5 a2 8 false rfl (by decide +kernel) (by decide) 1 k2 w2
    change c.kind = 1#64 at tag1
    simp [takeBranch, tag1] at one
    exact closedEvent one rfl
  have a3 : Active c p s t3 3 := a2.fall (by decide)
  have in3 : t3.regs.get? .x10 = some (c.input) := (readFall _ _ _ _ (by decide) (by decide)).trans in2
  let t4 := writeAdvanced c.base 3 t3 .x10 c.size
  have e3 : Segment c p t3 [eventAt c 3] t4 := readSized b im a3 in3
  have a4 : Active c p s t4 4 := a3.write .x10 c.size rfl (by decide)
  have in4 : t4.regs.get? .x10 = some (c.size) := readAdvancedSame _ _ _ _ _ (by decide)
  let t5 := jumpAdvanced c.base 4 t4 (sitePC c.base 24)
  have e4 : Segment c p t4 [eventAt c 4] t5 :=
    closedEvent (jumpRelative b a4.stable (a4.image im) 4 24 a4.pc 54 rfl (by decide +kernel) (by decide)) rfl
  have a5 : Active c p s t5 24 := a4.jump 
  have in5 : t5.regs.get? .x10 = some (c.size) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans in4
  have output := (a5.stable.1.registers .x11 rfl).trans b.initialOutput
  obtain ⟨final, rest, stable, zero, returned, mem⟩ := writeResult b a5 im (c.size) output in5
  exact ⟨final, e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (rest))))), stable, zero, returned, mem⟩

private theorem path_stream {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (tag1 : c.kind ≠ 1) (tag7 : c.kind = 7) :
    ∃ final, Segment c p s [eventAt c 0, eventAt c 1, eventAt c 2, eventAt c 5, eventAt c 6, eventAt c 7, eventAt c 8, eventAt c 9, eventAt c 10, eventAt c 24, eventAt c 25, eventAt c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.regs.get? .PC = some c.stop ∧
      final.mem = (patchWord s (p.physical c.output) ((c.count <<< (4 : Nat)) + 64)).mem := by
  let t1 := writeAdvanced c.base 0 s .x5 c.kind
  obtain ⟨e0, a1⟩ := startKind b im
  have k1 : t1.regs.get? .x5 = some c.kind := readAdvancedSame _ _ _ _ _ (by decide)
  have in1 : t1.regs.get? .x10 = some c.input := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans b.initialInput
  let t2 := writeAdvanced c.base 1 t1 .x12 1#64
  have e1 : Segment c p t1 [eventAt c 1] t2 :=
    closedEvent (literal b im 1 a1 (.Regidx 12) .x12 (by decide) 1 rfl 1 rfl 1 (fun _ => rfl)) rfl
  have a2 : Active c p s t2 2 := a1.write .x12 1#64 rfl (by decide)
  have k2 : t2.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k1
  have w2 : t2.regs.get? .x12 = some (1#64) := readAdvancedSame _ _ _ _ _ (by decide)
  have in2 : t2.regs.get? .x10 = some (c.input) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans in1
  let t3 := jumpAdvanced c.base 2 t2 (sitePC c.base 5)
  have e2 : Segment c p t2 [eventAt c 2] t3 := by
    have one := closedCompare b im 2 5 a2 8 false rfl (by decide +kernel) (by decide) 1 k2 w2
    change c.kind ≠ 1#64 at tag1
    simp [takeBranch, tag1] at one
    exact closedEvent one rfl
  have a3 : Active c p s t3 5 := a2.jump 
  have k3 : t3.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k2
  have in3 : t3.regs.get? .x10 = some (c.input) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans in2
  let t4 := writeAdvanced c.base 5 t3 .x12 7#64
  have e3 : Segment c p t3 [eventAt c 5] t4 :=
    closedEvent (literal b im 5 a3 (.Regidx 12) .x12 (by decide) 7 rfl 7 rfl 7 (fun _ => rfl)) rfl
  have a4 : Active c p s t4 6 := a3.write .x12 7#64 rfl (by decide)
  have k4 : t4.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k3
  have w4 : t4.regs.get? .x12 = some (7#64) := readAdvancedSame _ _ _ _ _ (by decide)
  have in4 : t4.regs.get? .x10 = some (c.input) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans in3
  let t5 := fallthrough c.base 6 t4
  have e4 : Segment c p t4 [eventAt c 6] t5 := by
    have one := closedCompare b im 6 11 a4 14 false rfl (by decide +kernel) (by decide) 7 k4 w4
    change c.kind = 7#64 at tag7
    simp [takeBranch, tag7] at one
    exact closedEvent one rfl
  have a5 : Active c p s t5 7 := a4.fall (by decide)
  have in5 : t5.regs.get? .x10 = some (c.input) := (readFall _ _ _ _ (by decide) (by decide)).trans in4
  let t6 := writeAdvanced c.base 7 t5 .x12 c.count
  have e5 : Segment c p t5 [eventAt c 7] t6 := readCount b im a5 in5 tag7
  have a6 : Active c p s t6 8 := a5.write .x12 c.count rfl (by decide)
  have w6 : t6.regs.get? .x12 = some (c.count) := readAdvancedSame _ _ _ _ _ (by decide)
  let t7 := writeAdvanced c.base 8 t6 .x12 (c.count <<< (4 : Nat))
  have e6 : Segment c p t6 [eventAt c 8] t7 := by
    have one : ClosedSingle c p 8 t6 t7 := by
      apply closedWrite b a6.stable (a6.image im) 8 a6.pc .x12 (c.count <<< (4 : Nat)) (by decide)
      intro m regs
      exact shift_left m (.Regidx 12) (.Regidx 12) 4 c.count (readR12 m _ (readPrepared regs (by decide) w6)) _ rfl
    exact closedEvent one rfl
  have a7 : Active c p s t7 9 := a6.write .x12 (c.count <<< (4 : Nat)) rfl (by decide)
  have w7 : t7.regs.get? .x12 = some ((c.count <<< (4 : Nat))) := readAdvancedSame _ _ _ _ _ (by decide)
  let t8 := writeAdvanced c.base 9 t7 .x10 ((c.count <<< (4 : Nat)) + 64)
  have e7 : Segment c p t7 [eventAt c 9] t8 := by
    have one : ClosedSingle c p 9 t7 t8 := by
      apply closedWrite b a7.stable (a7.image im) 9 a7.pc .x10 ((c.count <<< (4 : Nat)) + 64) (by decide)
      intro m regs
      exact execute_addi m _ (.Regidx 12) (.Regidx 10) 64 _ (readR12 m _ (readPrepared regs (by decide) w7)) rfl
    exact closedEvent one rfl
  have a8 : Active c p s t8 10 := a7.write .x10 ((c.count <<< (4 : Nat)) + 64) rfl (by decide)
  have in8 : t8.regs.get? .x10 = some (((c.count <<< (4 : Nat)) + 64)) := readAdvancedSame _ _ _ _ _ (by decide)
  let t9 := jumpAdvanced c.base 10 t8 (sitePC c.base 24)
  have e8 : Segment c p t8 [eventAt c 10] t9 :=
    closedEvent (jumpRelative b a8.stable (a8.image im) 10 24 a8.pc 38 rfl (by decide +kernel) (by decide)) rfl
  have a9 : Active c p s t9 24 := a8.jump 
  have in9 : t9.regs.get? .x10 = some (((c.count <<< (4 : Nat)) + 64)) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans in8
  have output := (a9.stable.1.registers .x11 rfl).trans b.initialOutput
  obtain ⟨final, rest, stable, zero, returned, mem⟩ := writeResult b a9 im ((c.count <<< (4 : Nat)) + 64) output in9
  exact ⟨final, e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (rest))))))))), stable, zero, returned, mem⟩

private theorem path_wake {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (tag1 : c.kind ≠ 1) (tag7 : c.kind ≠ 7) (tag2 : c.kind = 2) :
    ∃ final, Segment c p s [eventAt c 0, eventAt c 1, eventAt c 2, eventAt c 5, eventAt c 6, eventAt c 11, eventAt c 12, eventAt c 13, eventAt c 14, eventAt c 24, eventAt c 25, eventAt c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.regs.get? .PC = some c.stop ∧
      final.mem = (patchWord s (p.physical c.output) (0)).mem := by
  let t1 := writeAdvanced c.base 0 s .x5 c.kind
  obtain ⟨e0, a1⟩ := startKind b im
  have k1 : t1.regs.get? .x5 = some c.kind := readAdvancedSame _ _ _ _ _ (by decide)
  let t2 := writeAdvanced c.base 1 t1 .x12 1#64
  have e1 : Segment c p t1 [eventAt c 1] t2 :=
    closedEvent (literal b im 1 a1 (.Regidx 12) .x12 (by decide) 1 rfl 1 rfl 1 (fun _ => rfl)) rfl
  have a2 : Active c p s t2 2 := a1.write .x12 1#64 rfl (by decide)
  have k2 : t2.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k1
  have w2 : t2.regs.get? .x12 = some (1#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t3 := jumpAdvanced c.base 2 t2 (sitePC c.base 5)
  have e2 : Segment c p t2 [eventAt c 2] t3 := by
    have one := closedCompare b im 2 5 a2 8 false rfl (by decide +kernel) (by decide) 1 k2 w2
    change c.kind ≠ 1#64 at tag1
    simp [takeBranch, tag1] at one
    exact closedEvent one rfl
  have a3 : Active c p s t3 5 := a2.jump 
  have k3 : t3.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k2
  let t4 := writeAdvanced c.base 5 t3 .x12 7#64
  have e3 : Segment c p t3 [eventAt c 5] t4 :=
    closedEvent (literal b im 5 a3 (.Regidx 12) .x12 (by decide) 7 rfl 7 rfl 7 (fun _ => rfl)) rfl
  have a4 : Active c p s t4 6 := a3.write .x12 7#64 rfl (by decide)
  have k4 : t4.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k3
  have w4 : t4.regs.get? .x12 = some (7#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t5 := jumpAdvanced c.base 6 t4 (sitePC c.base 11)
  have e4 : Segment c p t4 [eventAt c 6] t5 := by
    have one := closedCompare b im 6 11 a4 14 false rfl (by decide +kernel) (by decide) 7 k4 w4
    change c.kind ≠ 7#64 at tag7
    simp [takeBranch, tag7] at one
    exact closedEvent one rfl
  have a5 : Active c p s t5 11 := a4.jump 
  have k5 : t5.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k4
  let t6 := writeAdvanced c.base 11 t5 .x12 2#64
  have e5 : Segment c p t5 [eventAt c 11] t6 :=
    closedEvent (literal b im 11 a5 (.Regidx 12) .x12 (by decide) 2 rfl 2 rfl 2 (fun _ => rfl)) rfl
  have a6 : Active c p s t6 12 := a5.write .x12 2#64 rfl (by decide)
  have k6 : t6.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k5
  have w6 : t6.regs.get? .x12 = some (2#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t7 := fallthrough c.base 12 t6
  have e6 : Segment c p t6 [eventAt c 12] t7 := by
    have one := closedCompare b im 12 15 a6 8 false rfl (by decide +kernel) (by decide) 2 k6 w6
    change c.kind = 2#64 at tag2
    simp [takeBranch, tag2] at one
    exact closedEvent one rfl
  have a7 : Active c p s t7 13 := a6.fall (by decide)
  let t8 := writeAdvanced c.base 13 t7 .x10 0#64
  have e7 : Segment c p t7 [eventAt c 13] t8 :=
    closedEvent (literal b im 13 a7 (.Regidx 10) .x10 (by decide) 0 rfl 0 rfl 0 (fun _ => rfl)) rfl
  have a8 : Active c p s t8 14 := a7.write .x10 0#64 rfl (by decide)
  have in8 : t8.regs.get? .x10 = some (0#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t9 := jumpAdvanced c.base 14 t8 (sitePC c.base 24)
  have e8 : Segment c p t8 [eventAt c 14] t9 :=
    closedEvent (jumpRelative b a8.stable (a8.image im) 14 24 a8.pc 28 rfl (by decide +kernel) (by decide)) rfl
  have a9 : Active c p s t9 24 := a8.jump 
  have in9 : t9.regs.get? .x10 = some (0#64) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans in8
  have output := (a9.stable.1.registers .x11 rfl).trans b.initialOutput
  obtain ⟨final, rest, stable, zero, returned, mem⟩ := writeResult b a9 im (0) output in9
  exact ⟨final, e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (rest))))))))), stable, zero, returned, mem⟩

private theorem path_connected {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (tag1 : c.kind ≠ 1) (tag7 : c.kind ≠ 7) (tag2 : c.kind ≠ 2) (tag3 : c.kind = 3) :
    ∃ final, Segment c p s [eventAt c 0, eventAt c 1, eventAt c 2, eventAt c 5, eventAt c 6, eventAt c 11, eventAt c 12, eventAt c 15, eventAt c 16, eventAt c 23, eventAt c 24, eventAt c 25, eventAt c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.regs.get? .PC = some c.stop ∧
      final.mem = (patchWord s (p.physical c.output) (16384)).mem := by
  let t1 := writeAdvanced c.base 0 s .x5 c.kind
  obtain ⟨e0, a1⟩ := startKind b im
  have k1 : t1.regs.get? .x5 = some c.kind := readAdvancedSame _ _ _ _ _ (by decide)
  let t2 := writeAdvanced c.base 1 t1 .x12 1#64
  have e1 : Segment c p t1 [eventAt c 1] t2 :=
    closedEvent (literal b im 1 a1 (.Regidx 12) .x12 (by decide) 1 rfl 1 rfl 1 (fun _ => rfl)) rfl
  have a2 : Active c p s t2 2 := a1.write .x12 1#64 rfl (by decide)
  have k2 : t2.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k1
  have w2 : t2.regs.get? .x12 = some (1#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t3 := jumpAdvanced c.base 2 t2 (sitePC c.base 5)
  have e2 : Segment c p t2 [eventAt c 2] t3 := by
    have one := closedCompare b im 2 5 a2 8 false rfl (by decide +kernel) (by decide) 1 k2 w2
    change c.kind ≠ 1#64 at tag1
    simp [takeBranch, tag1] at one
    exact closedEvent one rfl
  have a3 : Active c p s t3 5 := a2.jump 
  have k3 : t3.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k2
  let t4 := writeAdvanced c.base 5 t3 .x12 7#64
  have e3 : Segment c p t3 [eventAt c 5] t4 :=
    closedEvent (literal b im 5 a3 (.Regidx 12) .x12 (by decide) 7 rfl 7 rfl 7 (fun _ => rfl)) rfl
  have a4 : Active c p s t4 6 := a3.write .x12 7#64 rfl (by decide)
  have k4 : t4.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k3
  have w4 : t4.regs.get? .x12 = some (7#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t5 := jumpAdvanced c.base 6 t4 (sitePC c.base 11)
  have e4 : Segment c p t4 [eventAt c 6] t5 := by
    have one := closedCompare b im 6 11 a4 14 false rfl (by decide +kernel) (by decide) 7 k4 w4
    change c.kind ≠ 7#64 at tag7
    simp [takeBranch, tag7] at one
    exact closedEvent one rfl
  have a5 : Active c p s t5 11 := a4.jump 
  have k5 : t5.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k4
  let t6 := writeAdvanced c.base 11 t5 .x12 2#64
  have e5 : Segment c p t5 [eventAt c 11] t6 :=
    closedEvent (literal b im 11 a5 (.Regidx 12) .x12 (by decide) 2 rfl 2 rfl 2 (fun _ => rfl)) rfl
  have a6 : Active c p s t6 12 := a5.write .x12 2#64 rfl (by decide)
  have k6 : t6.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k5
  have w6 : t6.regs.get? .x12 = some (2#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t7 := jumpAdvanced c.base 12 t6 (sitePC c.base 15)
  have e6 : Segment c p t6 [eventAt c 12] t7 := by
    have one := closedCompare b im 12 15 a6 8 false rfl (by decide +kernel) (by decide) 2 k6 w6
    change c.kind ≠ 2#64 at tag2
    simp [takeBranch, tag2] at one
    exact closedEvent one rfl
  have a7 : Active c p s t7 15 := a6.jump 
  have k7 : t7.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k6
  let t8 := writeAdvanced c.base 15 t7 .x12 3#64
  have e7 : Segment c p t7 [eventAt c 15] t8 :=
    closedEvent (literal b im 15 a7 (.Regidx 12) .x12 (by decide) 3 rfl 3 rfl 3 (fun _ => rfl)) rfl
  have a8 : Active c p s t8 16 := a7.write .x12 3#64 rfl (by decide)
  have k8 : t8.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k7
  have w8 : t8.regs.get? .x12 = some (3#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t9 := jumpAdvanced c.base 16 t8 (sitePC c.base 23)
  have e8 : Segment c p t8 [eventAt c 16] t9 := by
    have one := closedCompare b im 16 23 a8 22 true rfl (by decide +kernel) (by decide) 3 k8 w8
    change c.kind = 3#64 at tag3
    simp [takeBranch, tag3] at one
    exact closedEvent one rfl
  have a9 : Active c p s t9 23 := a8.jump 
  let t10 := writeAdvanced c.base 23 t9 .x10 16384#64
  have e9 : Segment c p t9 [eventAt c 23] t10 := by
    have one : ClosedSingle c p 23 t9 t10 := by
      apply closedWrite b a9.stable (a9.image im) 23 a9.pc .x10 16384#64 (by decide)
      intro m _
      exact execute_lui m (.Regidx 10) 4 _ rfl
    exact closedEvent one rfl
  have a10 : Active c p s t10 24 := a9.write .x10 16384#64 rfl (by decide)
  have in10 : t10.regs.get? .x10 = some (16384#64) := readAdvancedSame _ _ _ _ _ (by decide)
  have output := (a10.stable.1.registers .x11 rfl).trans b.initialOutput
  obtain ⟨final, rest, stable, zero, returned, mem⟩ := writeResult b a10 im (16384) output in10
  exact ⟨final, e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (rest)))))))))), stable, zero, returned, mem⟩

private theorem path_dial {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (tag1 : c.kind ≠ 1) (tag7 : c.kind ≠ 7) (tag2 : c.kind ≠ 2) (tag3 : c.kind ≠ 3) (tag4 : c.kind = 4) :
    ∃ final, Segment c p s [eventAt c 0, eventAt c 1, eventAt c 2, eventAt c 5, eventAt c 6, eventAt c 11, eventAt c 12, eventAt c 15, eventAt c 16, eventAt c 17, eventAt c 18, eventAt c 23, eventAt c 24, eventAt c 25, eventAt c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.regs.get? .PC = some c.stop ∧
      final.mem = (patchWord s (p.physical c.output) (16384)).mem := by
  let t1 := writeAdvanced c.base 0 s .x5 c.kind
  obtain ⟨e0, a1⟩ := startKind b im
  have k1 : t1.regs.get? .x5 = some c.kind := readAdvancedSame _ _ _ _ _ (by decide)
  let t2 := writeAdvanced c.base 1 t1 .x12 1#64
  have e1 : Segment c p t1 [eventAt c 1] t2 :=
    closedEvent (literal b im 1 a1 (.Regidx 12) .x12 (by decide) 1 rfl 1 rfl 1 (fun _ => rfl)) rfl
  have a2 : Active c p s t2 2 := a1.write .x12 1#64 rfl (by decide)
  have k2 : t2.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k1
  have w2 : t2.regs.get? .x12 = some (1#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t3 := jumpAdvanced c.base 2 t2 (sitePC c.base 5)
  have e2 : Segment c p t2 [eventAt c 2] t3 := by
    have one := closedCompare b im 2 5 a2 8 false rfl (by decide +kernel) (by decide) 1 k2 w2
    change c.kind ≠ 1#64 at tag1
    simp [takeBranch, tag1] at one
    exact closedEvent one rfl
  have a3 : Active c p s t3 5 := a2.jump 
  have k3 : t3.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k2
  let t4 := writeAdvanced c.base 5 t3 .x12 7#64
  have e3 : Segment c p t3 [eventAt c 5] t4 :=
    closedEvent (literal b im 5 a3 (.Regidx 12) .x12 (by decide) 7 rfl 7 rfl 7 (fun _ => rfl)) rfl
  have a4 : Active c p s t4 6 := a3.write .x12 7#64 rfl (by decide)
  have k4 : t4.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k3
  have w4 : t4.regs.get? .x12 = some (7#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t5 := jumpAdvanced c.base 6 t4 (sitePC c.base 11)
  have e4 : Segment c p t4 [eventAt c 6] t5 := by
    have one := closedCompare b im 6 11 a4 14 false rfl (by decide +kernel) (by decide) 7 k4 w4
    change c.kind ≠ 7#64 at tag7
    simp [takeBranch, tag7] at one
    exact closedEvent one rfl
  have a5 : Active c p s t5 11 := a4.jump 
  have k5 : t5.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k4
  let t6 := writeAdvanced c.base 11 t5 .x12 2#64
  have e5 : Segment c p t5 [eventAt c 11] t6 :=
    closedEvent (literal b im 11 a5 (.Regidx 12) .x12 (by decide) 2 rfl 2 rfl 2 (fun _ => rfl)) rfl
  have a6 : Active c p s t6 12 := a5.write .x12 2#64 rfl (by decide)
  have k6 : t6.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k5
  have w6 : t6.regs.get? .x12 = some (2#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t7 := jumpAdvanced c.base 12 t6 (sitePC c.base 15)
  have e6 : Segment c p t6 [eventAt c 12] t7 := by
    have one := closedCompare b im 12 15 a6 8 false rfl (by decide +kernel) (by decide) 2 k6 w6
    change c.kind ≠ 2#64 at tag2
    simp [takeBranch, tag2] at one
    exact closedEvent one rfl
  have a7 : Active c p s t7 15 := a6.jump 
  have k7 : t7.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k6
  let t8 := writeAdvanced c.base 15 t7 .x12 3#64
  have e7 : Segment c p t7 [eventAt c 15] t8 :=
    closedEvent (literal b im 15 a7 (.Regidx 12) .x12 (by decide) 3 rfl 3 rfl 3 (fun _ => rfl)) rfl
  have a8 : Active c p s t8 16 := a7.write .x12 3#64 rfl (by decide)
  have k8 : t8.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k7
  have w8 : t8.regs.get? .x12 = some (3#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t9 := fallthrough c.base 16 t8
  have e8 : Segment c p t8 [eventAt c 16] t9 := by
    have one := closedCompare b im 16 23 a8 22 true rfl (by decide +kernel) (by decide) 3 k8 w8
    change c.kind ≠ 3#64 at tag3
    simp [takeBranch, tag3] at one
    exact closedEvent one rfl
  have a9 : Active c p s t9 17 := a8.fall (by decide)
  have k9 : t9.regs.get? .x5 = some (c.kind) := (readFall _ _ _ _ (by decide) (by decide)).trans k8
  let t10 := writeAdvanced c.base 17 t9 .x12 4#64
  have e9 : Segment c p t9 [eventAt c 17] t10 :=
    closedEvent (literal b im 17 a9 (.Regidx 12) .x12 (by decide) 4 rfl 4 rfl 4 (fun _ => rfl)) rfl
  have a10 : Active c p s t10 18 := a9.write .x12 4#64 rfl (by decide)
  have k10 : t10.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k9
  have w10 : t10.regs.get? .x12 = some (4#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t11 := jumpAdvanced c.base 18 t10 (sitePC c.base 23)
  have e10 : Segment c p t10 [eventAt c 18] t11 := by
    have one := closedCompare b im 18 23 a10 16 true rfl (by decide +kernel) (by decide) 4 k10 w10
    change c.kind = 4#64 at tag4
    simp [takeBranch, tag4] at one
    exact closedEvent one rfl
  have a11 : Active c p s t11 23 := a10.jump 
  let t12 := writeAdvanced c.base 23 t11 .x10 16384#64
  have e11 : Segment c p t11 [eventAt c 23] t12 := by
    have one : ClosedSingle c p 23 t11 t12 := by
      apply closedWrite b a11.stable (a11.image im) 23 a11.pc .x10 16384#64 (by decide)
      intro m _
      exact execute_lui m (.Regidx 10) 4 _ rfl
    exact closedEvent one rfl
  have a12 : Active c p s t12 24 := a11.write .x10 16384#64 rfl (by decide)
  have in12 : t12.regs.get? .x10 = some (16384#64) := readAdvancedSame _ _ _ _ _ (by decide)
  have output := (a12.stable.1.registers .x11 rfl).trans b.initialOutput
  obtain ⟨final, rest, stable, zero, returned, mem⟩ := writeResult b a12 im (16384) output in12
  exact ⟨final, e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (rest)))))))))))), stable, zero, returned, mem⟩

private theorem path_closed {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (tag1 : c.kind ≠ 1) (tag7 : c.kind ≠ 7) (tag2 : c.kind ≠ 2) (tag3 : c.kind ≠ 3) (tag4 : c.kind ≠ 4) (tag5 : c.kind = 5) :
    ∃ final, Segment c p s [eventAt c 0, eventAt c 1, eventAt c 2, eventAt c 5, eventAt c 6, eventAt c 11, eventAt c 12, eventAt c 15, eventAt c 16, eventAt c 17, eventAt c 18, eventAt c 19, eventAt c 20, eventAt c 23, eventAt c 24, eventAt c 25, eventAt c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.regs.get? .PC = some c.stop ∧
      final.mem = (patchWord s (p.physical c.output) (16384)).mem := by
  let t1 := writeAdvanced c.base 0 s .x5 c.kind
  obtain ⟨e0, a1⟩ := startKind b im
  have k1 : t1.regs.get? .x5 = some c.kind := readAdvancedSame _ _ _ _ _ (by decide)
  let t2 := writeAdvanced c.base 1 t1 .x12 1#64
  have e1 : Segment c p t1 [eventAt c 1] t2 :=
    closedEvent (literal b im 1 a1 (.Regidx 12) .x12 (by decide) 1 rfl 1 rfl 1 (fun _ => rfl)) rfl
  have a2 : Active c p s t2 2 := a1.write .x12 1#64 rfl (by decide)
  have k2 : t2.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k1
  have w2 : t2.regs.get? .x12 = some (1#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t3 := jumpAdvanced c.base 2 t2 (sitePC c.base 5)
  have e2 : Segment c p t2 [eventAt c 2] t3 := by
    have one := closedCompare b im 2 5 a2 8 false rfl (by decide +kernel) (by decide) 1 k2 w2
    change c.kind ≠ 1#64 at tag1
    simp [takeBranch, tag1] at one
    exact closedEvent one rfl
  have a3 : Active c p s t3 5 := a2.jump 
  have k3 : t3.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k2
  let t4 := writeAdvanced c.base 5 t3 .x12 7#64
  have e3 : Segment c p t3 [eventAt c 5] t4 :=
    closedEvent (literal b im 5 a3 (.Regidx 12) .x12 (by decide) 7 rfl 7 rfl 7 (fun _ => rfl)) rfl
  have a4 : Active c p s t4 6 := a3.write .x12 7#64 rfl (by decide)
  have k4 : t4.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k3
  have w4 : t4.regs.get? .x12 = some (7#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t5 := jumpAdvanced c.base 6 t4 (sitePC c.base 11)
  have e4 : Segment c p t4 [eventAt c 6] t5 := by
    have one := closedCompare b im 6 11 a4 14 false rfl (by decide +kernel) (by decide) 7 k4 w4
    change c.kind ≠ 7#64 at tag7
    simp [takeBranch, tag7] at one
    exact closedEvent one rfl
  have a5 : Active c p s t5 11 := a4.jump 
  have k5 : t5.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k4
  let t6 := writeAdvanced c.base 11 t5 .x12 2#64
  have e5 : Segment c p t5 [eventAt c 11] t6 :=
    closedEvent (literal b im 11 a5 (.Regidx 12) .x12 (by decide) 2 rfl 2 rfl 2 (fun _ => rfl)) rfl
  have a6 : Active c p s t6 12 := a5.write .x12 2#64 rfl (by decide)
  have k6 : t6.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k5
  have w6 : t6.regs.get? .x12 = some (2#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t7 := jumpAdvanced c.base 12 t6 (sitePC c.base 15)
  have e6 : Segment c p t6 [eventAt c 12] t7 := by
    have one := closedCompare b im 12 15 a6 8 false rfl (by decide +kernel) (by decide) 2 k6 w6
    change c.kind ≠ 2#64 at tag2
    simp [takeBranch, tag2] at one
    exact closedEvent one rfl
  have a7 : Active c p s t7 15 := a6.jump 
  have k7 : t7.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k6
  let t8 := writeAdvanced c.base 15 t7 .x12 3#64
  have e7 : Segment c p t7 [eventAt c 15] t8 :=
    closedEvent (literal b im 15 a7 (.Regidx 12) .x12 (by decide) 3 rfl 3 rfl 3 (fun _ => rfl)) rfl
  have a8 : Active c p s t8 16 := a7.write .x12 3#64 rfl (by decide)
  have k8 : t8.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k7
  have w8 : t8.regs.get? .x12 = some (3#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t9 := fallthrough c.base 16 t8
  have e8 : Segment c p t8 [eventAt c 16] t9 := by
    have one := closedCompare b im 16 23 a8 22 true rfl (by decide +kernel) (by decide) 3 k8 w8
    change c.kind ≠ 3#64 at tag3
    simp [takeBranch, tag3] at one
    exact closedEvent one rfl
  have a9 : Active c p s t9 17 := a8.fall (by decide)
  have k9 : t9.regs.get? .x5 = some (c.kind) := (readFall _ _ _ _ (by decide) (by decide)).trans k8
  let t10 := writeAdvanced c.base 17 t9 .x12 4#64
  have e9 : Segment c p t9 [eventAt c 17] t10 :=
    closedEvent (literal b im 17 a9 (.Regidx 12) .x12 (by decide) 4 rfl 4 rfl 4 (fun _ => rfl)) rfl
  have a10 : Active c p s t10 18 := a9.write .x12 4#64 rfl (by decide)
  have k10 : t10.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k9
  have w10 : t10.regs.get? .x12 = some (4#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t11 := fallthrough c.base 18 t10
  have e10 : Segment c p t10 [eventAt c 18] t11 := by
    have one := closedCompare b im 18 23 a10 16 true rfl (by decide +kernel) (by decide) 4 k10 w10
    change c.kind ≠ 4#64 at tag4
    simp [takeBranch, tag4] at one
    exact closedEvent one rfl
  have a11 : Active c p s t11 19 := a10.fall (by decide)
  have k11 : t11.regs.get? .x5 = some (c.kind) := (readFall _ _ _ _ (by decide) (by decide)).trans k10
  let t12 := writeAdvanced c.base 19 t11 .x12 5#64
  have e11 : Segment c p t11 [eventAt c 19] t12 :=
    closedEvent (literal b im 19 a11 (.Regidx 12) .x12 (by decide) 5 rfl 5 rfl 5 (fun _ => rfl)) rfl
  have a12 : Active c p s t12 20 := a11.write .x12 5#64 rfl (by decide)
  have k12 : t12.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k11
  have w12 : t12.regs.get? .x12 = some (5#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t13 := jumpAdvanced c.base 20 t12 (sitePC c.base 23)
  have e12 : Segment c p t12 [eventAt c 20] t13 := by
    have one := closedCompare b im 20 23 a12 10 true rfl (by decide +kernel) (by decide) 5 k12 w12
    change c.kind = 5#64 at tag5
    simp [takeBranch, tag5] at one
    exact closedEvent one rfl
  have a13 : Active c p s t13 23 := a12.jump 
  let t14 := writeAdvanced c.base 23 t13 .x10 16384#64
  have e13 : Segment c p t13 [eventAt c 23] t14 := by
    have one : ClosedSingle c p 23 t13 t14 := by
      apply closedWrite b a13.stable (a13.image im) 23 a13.pc .x10 16384#64 (by decide)
      intro m _
      exact execute_lui m (.Regidx 10) 4 _ rfl
    exact closedEvent one rfl
  have a14 : Active c p s t14 24 := a13.write .x10 16384#64 rfl (by decide)
  have in14 : t14.regs.get? .x10 = some (16384#64) := readAdvancedSame _ _ _ _ _ (by decide)
  have output := (a14.stable.1.registers .x11 rfl).trans b.initialOutput
  obtain ⟨final, rest, stable, zero, returned, mem⟩ := writeResult b a14 im (16384) output in14
  exact ⟨final, e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (rest)))))))))))))), stable, zero, returned, mem⟩

private theorem path_other {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (tag1 : c.kind ≠ 1) (tag7 : c.kind ≠ 7) (tag2 : c.kind ≠ 2) (tag3 : c.kind ≠ 3) (tag4 : c.kind ≠ 4) (tag5 : c.kind ≠ 5) :
    ∃ final, Segment c p s [eventAt c 0, eventAt c 1, eventAt c 2, eventAt c 5, eventAt c 6, eventAt c 11, eventAt c 12, eventAt c 15, eventAt c 16, eventAt c 17, eventAt c 18, eventAt c 19, eventAt c 20, eventAt c 21, eventAt c 22, eventAt c 24, eventAt c 25, eventAt c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.regs.get? .PC = some c.stop ∧
      final.mem = (patchWord s (p.physical c.output) (1024)).mem := by
  let t1 := writeAdvanced c.base 0 s .x5 c.kind
  obtain ⟨e0, a1⟩ := startKind b im
  have k1 : t1.regs.get? .x5 = some c.kind := readAdvancedSame _ _ _ _ _ (by decide)
  let t2 := writeAdvanced c.base 1 t1 .x12 1#64
  have e1 : Segment c p t1 [eventAt c 1] t2 :=
    closedEvent (literal b im 1 a1 (.Regidx 12) .x12 (by decide) 1 rfl 1 rfl 1 (fun _ => rfl)) rfl
  have a2 : Active c p s t2 2 := a1.write .x12 1#64 rfl (by decide)
  have k2 : t2.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k1
  have w2 : t2.regs.get? .x12 = some (1#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t3 := jumpAdvanced c.base 2 t2 (sitePC c.base 5)
  have e2 : Segment c p t2 [eventAt c 2] t3 := by
    have one := closedCompare b im 2 5 a2 8 false rfl (by decide +kernel) (by decide) 1 k2 w2
    change c.kind ≠ 1#64 at tag1
    simp [takeBranch, tag1] at one
    exact closedEvent one rfl
  have a3 : Active c p s t3 5 := a2.jump 
  have k3 : t3.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k2
  let t4 := writeAdvanced c.base 5 t3 .x12 7#64
  have e3 : Segment c p t3 [eventAt c 5] t4 :=
    closedEvent (literal b im 5 a3 (.Regidx 12) .x12 (by decide) 7 rfl 7 rfl 7 (fun _ => rfl)) rfl
  have a4 : Active c p s t4 6 := a3.write .x12 7#64 rfl (by decide)
  have k4 : t4.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k3
  have w4 : t4.regs.get? .x12 = some (7#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t5 := jumpAdvanced c.base 6 t4 (sitePC c.base 11)
  have e4 : Segment c p t4 [eventAt c 6] t5 := by
    have one := closedCompare b im 6 11 a4 14 false rfl (by decide +kernel) (by decide) 7 k4 w4
    change c.kind ≠ 7#64 at tag7
    simp [takeBranch, tag7] at one
    exact closedEvent one rfl
  have a5 : Active c p s t5 11 := a4.jump 
  have k5 : t5.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k4
  let t6 := writeAdvanced c.base 11 t5 .x12 2#64
  have e5 : Segment c p t5 [eventAt c 11] t6 :=
    closedEvent (literal b im 11 a5 (.Regidx 12) .x12 (by decide) 2 rfl 2 rfl 2 (fun _ => rfl)) rfl
  have a6 : Active c p s t6 12 := a5.write .x12 2#64 rfl (by decide)
  have k6 : t6.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k5
  have w6 : t6.regs.get? .x12 = some (2#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t7 := jumpAdvanced c.base 12 t6 (sitePC c.base 15)
  have e6 : Segment c p t6 [eventAt c 12] t7 := by
    have one := closedCompare b im 12 15 a6 8 false rfl (by decide +kernel) (by decide) 2 k6 w6
    change c.kind ≠ 2#64 at tag2
    simp [takeBranch, tag2] at one
    exact closedEvent one rfl
  have a7 : Active c p s t7 15 := a6.jump 
  have k7 : t7.regs.get? .x5 = some (c.kind) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans k6
  let t8 := writeAdvanced c.base 15 t7 .x12 3#64
  have e7 : Segment c p t7 [eventAt c 15] t8 :=
    closedEvent (literal b im 15 a7 (.Regidx 12) .x12 (by decide) 3 rfl 3 rfl 3 (fun _ => rfl)) rfl
  have a8 : Active c p s t8 16 := a7.write .x12 3#64 rfl (by decide)
  have k8 : t8.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k7
  have w8 : t8.regs.get? .x12 = some (3#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t9 := fallthrough c.base 16 t8
  have e8 : Segment c p t8 [eventAt c 16] t9 := by
    have one := closedCompare b im 16 23 a8 22 true rfl (by decide +kernel) (by decide) 3 k8 w8
    change c.kind ≠ 3#64 at tag3
    simp [takeBranch, tag3] at one
    exact closedEvent one rfl
  have a9 : Active c p s t9 17 := a8.fall (by decide)
  have k9 : t9.regs.get? .x5 = some (c.kind) := (readFall _ _ _ _ (by decide) (by decide)).trans k8
  let t10 := writeAdvanced c.base 17 t9 .x12 4#64
  have e9 : Segment c p t9 [eventAt c 17] t10 :=
    closedEvent (literal b im 17 a9 (.Regidx 12) .x12 (by decide) 4 rfl 4 rfl 4 (fun _ => rfl)) rfl
  have a10 : Active c p s t10 18 := a9.write .x12 4#64 rfl (by decide)
  have k10 : t10.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k9
  have w10 : t10.regs.get? .x12 = some (4#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t11 := fallthrough c.base 18 t10
  have e10 : Segment c p t10 [eventAt c 18] t11 := by
    have one := closedCompare b im 18 23 a10 16 true rfl (by decide +kernel) (by decide) 4 k10 w10
    change c.kind ≠ 4#64 at tag4
    simp [takeBranch, tag4] at one
    exact closedEvent one rfl
  have a11 : Active c p s t11 19 := a10.fall (by decide)
  have k11 : t11.regs.get? .x5 = some (c.kind) := (readFall _ _ _ _ (by decide) (by decide)).trans k10
  let t12 := writeAdvanced c.base 19 t11 .x12 5#64
  have e11 : Segment c p t11 [eventAt c 19] t12 :=
    closedEvent (literal b im 19 a11 (.Regidx 12) .x12 (by decide) 5 rfl 5 rfl 5 (fun _ => rfl)) rfl
  have a12 : Active c p s t12 20 := a11.write .x12 5#64 rfl (by decide)
  have k12 : t12.regs.get? .x5 = some (c.kind) := (readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans k11
  have w12 : t12.regs.get? .x12 = some (5#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t13 := fallthrough c.base 20 t12
  have e12 : Segment c p t12 [eventAt c 20] t13 := by
    have one := closedCompare b im 20 23 a12 10 true rfl (by decide +kernel) (by decide) 5 k12 w12
    change c.kind ≠ 5#64 at tag5
    simp [takeBranch, tag5] at one
    exact closedEvent one rfl
  have a13 : Active c p s t13 21 := a12.fall (by decide)
  let t14 := writeAdvanced c.base 21 t13 .x10 1024#64
  have e13 : Segment c p t13 [eventAt c 21] t14 :=
    closedEvent (literal b im 21 a13 (.Regidx 10) .x10 (by decide) 1024 rfl 1024 rfl 1024 (fun _ => rfl)) rfl
  have a14 : Active c p s t14 22 := a13.write .x10 1024#64 rfl (by decide)
  have in14 : t14.regs.get? .x10 = some (1024#64) := readAdvancedSame _ _ _ _ _ (by decide)
  let t15 := jumpAdvanced c.base 22 t14 (sitePC c.base 24)
  have e14 : Segment c p t14 [eventAt c 22] t15 :=
    closedEvent (jumpRelative b a14.stable (a14.image im) 22 24 a14.pc 4 rfl (by decide +kernel) (by decide)) rfl
  have a15 : Active c p s t15 24 := a14.jump 
  have in15 : t15.regs.get? .x10 = some (1024#64) := (readJumped _ _ _ _ _ (by decide) (by decide)).trans in14
  have output := (a15.stable.1.registers .x11 rfl).trans b.initialOutput
  obtain ⟨final, rest, stable, zero, returned, mem⟩ := writeResult b a15 im (1024) output in15
  exact ⟨final, e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans (rest))))))))))))))), stable, zero, returned, mem⟩

theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (callTrace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.regs.get? .PC = some c.stop ∧ final.mem = (resultState c p s).mem := by
  by_cases tag1 : c.kind = 1
  · obtain ⟨final, run, stable, zero, returned, mem⟩ := path_send b im tag1
    refine ⟨final, ?_, stable, zero, returned, ?_⟩
    · simpa [callTrace, callSites, tag1] using run.close returned
    · simpa [resultState, tag1, bytesNeeded] using mem
  by_cases tag7 : c.kind = 7
  · obtain ⟨final, run, stable, zero, returned, mem⟩ := path_stream b im tag1 tag7
    refine ⟨final, ?_, stable, zero, returned, ?_⟩
    · simpa [callTrace, callSites, tag1, tag7] using run.close returned
    · simpa only [resultState, ← streamBits tag7] using mem
  by_cases tag2 : c.kind = 2
  · obtain ⟨final, run, stable, zero, returned, mem⟩ := path_wake b im tag1 tag7 tag2
    refine ⟨final, ?_, stable, zero, returned, ?_⟩
    · simpa [callTrace, callSites, tag1, tag7, tag2] using run.close returned
    · simpa [resultState, tag2, bytesNeeded] using mem
  by_cases tag3 : c.kind = 3
  · obtain ⟨final, run, stable, zero, returned, mem⟩ := path_connected b im tag1 tag7 tag2 tag3
    refine ⟨final, ?_, stable, zero, returned, ?_⟩
    · simpa [callTrace, callSites, tag1, tag7, tag2, tag3] using run.close returned
    · simpa [resultState, tag3, bytesNeeded] using mem
  by_cases tag4 : c.kind = 4
  · obtain ⟨final, run, stable, zero, returned, mem⟩ := path_dial b im tag1 tag7 tag2 tag3 tag4
    refine ⟨final, ?_, stable, zero, returned, ?_⟩
    · simpa [callTrace, callSites, tag1, tag7, tag2, tag3, tag4] using run.close returned
    · simpa [resultState, tag4, bytesNeeded] using mem
  by_cases tag5 : c.kind = 5
  · obtain ⟨final, run, stable, zero, returned, mem⟩ := path_closed b im tag1 tag7 tag2 tag3 tag4 tag5
    refine ⟨final, ?_, stable, zero, returned, ?_⟩
    · simpa [callTrace, callSites, tag1, tag7, tag2, tag3, tag4, tag5] using run.close returned
    · simpa [resultState, tag5, bytesNeeded] using mem
  · change c.kind ≠ 1#64 at tag1
    change c.kind ≠ 7#64 at tag7
    change c.kind ≠ 2#64 at tag2
    change c.kind ≠ 3#64 at tag3
    change c.kind ≠ 4#64 at tag4
    change c.kind ≠ 5#64 at tag5
    obtain ⟨final, run, stable, zero, returned, mem⟩ := path_other b im tag1 tag7 tag2 tag3 tag4 tag5
    refine ⟨final, ?_, stable, zero, returned, ?_⟩
    · simpa [callTrace, callSites, tag1, tag7, tag2, tag3, tag4, tag5] using run.close returned

    · have neq (k : Nat) (small : k < 2^64) (different : c.kind ≠ BitVec.ofNat 64 k) :
          c.kind.toNat ≠ k := by
        intro same
        exact different (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using same))
      have n1 := neq 1 (by decide) tag1
      have n2 := neq 2 (by decide) tag2
      have n3 := neq 3 (by decide) tag3
      have n4 := neq 4 (by decide) tag4
      have n5 := neq 5 (by decide) tag5
      have n7 := neq 7 (by decide) tag7
      have result : bytesNeeded c.kind.toNat c.size.toNat c.count.toNat = 1024 := by
        unfold bytesNeeded
        split <;> simp_all
      simpa [resultState, result] using mem

end Libp2p.QuicNeed.RISCV64
