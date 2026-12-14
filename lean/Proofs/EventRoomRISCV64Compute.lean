import Proofs.EventRoomRISCV64Classify

namespace Libp2p.EventRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option linter.unusedSimpArgs false

theorem pushLiteral {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (i j : Fin 39) (a : Active c p s t i) (imm : BitVec 12) (value : Address)
    (shape : (siteAt i).scalar = .ITYPE (imm, .Regidx 0, .Regidx 16, .ADDI))
    (bits : sign_extend (m := 64) imm = value)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (observed : observe c.base (siteAt i) t = eventAt c i) :
    Segment c p t [eventAt c i] (writeAdvanced c.base i t .x16 value) ∧
    Active c p s (writeAdvanced c.base i t .x16 value) j :=
  ⟨closedEvent (literal b im i a (.Regidx 16) .x16 (by decide) imm shape value bits value (fun _ => rfl)) observed,
    a.write .x16 value rfl adjacent⟩

theorem liftIntoX16 {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 35) :
    Segment c p t [eventAt c 35] (writeAdvanced c.base 35 t .x16 16384) ∧
    Active c p s (writeAdvanced c.base 35 t .x16 16384) 36 := by
  have result : ClosedSingle c p 35 t (writeAdvanced c.base 35 t .x16 16384) := by
    apply closedWrite b a.stable (a.image im) 35 a.pc .x16 16384 (by decide)
    intro m _
    exact ShellSize.RISCV64.execute_lui m (.Regidx 16) 4 _ rfl
  exact ⟨closedEvent result rfl, a.write .x16 16384 rfl (by decide)⟩

theorem scaledWord (count increment : Address) :
    (count <<< (4 : Nat)) + increment = BitVec.ofNat 64 (increment.toNat + 16 * count.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Nat.mod_add_mod]
  congr 1
  omega

theorem computeShift {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (i j : Fin 39) (a : Active c p s t i) (word : Address)
    (val : t.regs.get? .x16 = some word)
    (shape : (siteAt i).scalar = .SHIFTIOP (4, .Regidx 16, .Regidx 16, .SLLI))
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (observed : observe c.base (siteAt i) t = eventAt c i) :
    Segment c p t [eventAt c i] (writeAdvanced c.base i t .x16 (word <<< (4 : Nat))) ∧
    Active c p s (writeAdvanced c.base i t .x16 (word <<< (4 : Nat))) j := by
  have step : ClosedSingle c p i t (writeAdvanced c.base i t .x16 (word <<< (4 : Nat))) := by
    apply closedWrite b a.stable (a.image im) i a.pc .x16 (word <<< (4 : Nat)) (by decide)
    intro m regs
    rw [shape]
    exact shift_left m (.Regidx 16) (.Regidx 16) 4 word
      (readR16 m _ (readPrepared regs (by decide) val)) _ rfl
  exact ⟨closedEvent step observed, a.write .x16 _ rfl adjacent⟩

theorem computeAdd {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (i j : Fin 39) (a : Active c p s t i) (word : Address) (offset : BitVec 12)
    (val : t.regs.get? .x16 = some word)
    (shape : (siteAt i).scalar = .ITYPE (offset, .Regidx 16, .Regidx 16, .ADDI))
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (observed : observe c.base (siteAt i) t = eventAt c i) :
    Segment c p t [eventAt c i] (writeAdvanced c.base i t .x16 (word + sign_extend (m := 64) offset)) ∧
    Active c p s (writeAdvanced c.base i t .x16 (word + sign_extend (m := 64) offset)) j := by
  have step : ClosedSingle c p i t (writeAdvanced c.base i t .x16 (word + sign_extend (m := 64) offset)) := by
    apply closedWrite b a.stable (a.image im) i a.pc .x16 _ (by decide)
    intro m regs
    rw [shape]
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 16) offset word
      (readR16 m _ (readPrepared regs (by decide) val)) rfl
  exact ⟨closedEvent step observed, a.write .x16 _ rfl adjacent⟩

theorem computeQueue {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 5) (base : t.regs.get? .x10 = some c.state)
    (off : t.regs.get? .x15 = some c.quicOffset) :
    Segment c p t [eventAt c 5] (writeAdvanced c.base 5 t .x15 c.queue) ∧
    Active c p s (writeAdvanced c.base 5 t .x15 c.queue) 6 := by
  have step : ClosedSingle c p 5 t (writeAdvanced c.base 5 t .x15 c.queue) := by
    apply closedWrite b a.stable (a.image im) 5 a.pc .x15 c.queue (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 10) (.Regidx 15) (.Regidx 15) .ADD).run m = _
    apply ShellSize.RISCV64.execute_add _ (.Regidx 15) (.Regidx 10) (.Regidx 15)
      c.quicOffset c.state _
      (readR15 m _ (readPrepared regs (by decide) off))
      (readR10 m _ (readPrepared regs (by decide) base))
    rw [BitVec.add_comm c.quicOffset c.state]
    rfl
  exact ⟨closedEvent step rfl, a.write .x15 c.queue rfl (by decide)⟩

theorem computeFree {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base) (a : Active c p s t 9)
    (start : t.regs.get? .x16 = some (c.quicSize - 24#64))
    (used : t.regs.get? .x17 = some c.quicUsed) :
    Segment c p t [eventAt c 9] (writeAdvanced c.base 9 t .x16 (c.quicSize - 24#64 - c.quicUsed)) ∧
    Active c p s (writeAdvanced c.base 9 t .x16 (c.quicSize - 24#64 - c.quicUsed)) 10 := by
  have step : ClosedSingle c p 9 t (writeAdvanced c.base 9 t .x16 (c.quicSize - 24#64 - c.quicUsed)) := by
    apply closedWrite b a.stable (a.image im) 9 a.pc .x16 _ (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 17) (.Regidx 16) (.Regidx 16) .SUB).run m = _
    simp only [execute_RTYPE, run_bind, run_pure,
      readR16 m _ (readPrepared regs (by decide) start),
      readR17 m _ (readPrepared regs (by decide) used), RETIRE_SUCCESS]
    rfl
  exact ⟨closedEvent step rfl, a.write .x16 _ rfl (by decide)⟩

end Libp2p.EventRoom.RISCV64
