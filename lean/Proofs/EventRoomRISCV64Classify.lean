import Proofs.EventRoomRISCV64Data

namespace Libp2p.EventRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option linter.unusedSimpArgs false

def afterTest (base : Address) (test branch taken _other : Fin 39)
    (tag : Address) (choose : Bool) (s : Machine) : Machine :=
  let read := writeAdvanced base test s .x14 tag
  if choose then jumpAdvanced base branch read (sitePC base taken) else fallthrough base branch read

theorem testKind {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (i j yes no : Fin 39) (a : Active c p s t i)
    (imm : BitVec 12) (tag : Address) (scalar : (siteAt i).scalar = .ITYPE (imm, .Regidx 0, .Regidx 14, .ADDI))
    (bits : sign_extend (m := 64) imm = tag)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (delta : BitVec 13) (equal : Bool)
    (shape : (siteAt j).scalar = .BTYPE (delta, .Regidx 14, .Regidx 13, if equal then .BEQ else .BNE))
    (jump : BitVec.ofNat 64 (siteAt j).offset + sign_extend (m := 64) delta =
      BitVec.ofNat 64 (siteAt yes).offset)
    (even : (siteAt yes).offset % 2 = 0)
    (fall : (siteAt j).offset + (siteAt j).encoding.width = (siteAt no).offset)
    (testEvent : ∀ machine, observe c.base (siteAt i) machine = eventAt c i)
    (branchEvent : ∀ machine, observe c.base (siteAt j) machine = eventAt c j)
    (kindReg : t.regs.get? .x13 = some c.kind)
    (choose : Bool) (decision : takeBranch equal c.kind tag ↔ choose = true) :
    Segment c p t [eventAt c i, eventAt c j] (afterTest c.base i j yes no tag choose t) ∧
      Active c p s (afterTest c.base i j yes no tag choose t) (if choose then yes else no) ∧
      (afterTest c.base i j yes no tag choose t).regs.get? .x13 = some c.kind := by
  let read := writeAdvanced c.base i t .x14 tag
  have load : ClosedSingle c p i t read :=
    literal b im i a (.Regidx 14) .x14 (by decide) imm scalar tag bits tag (fun _ => rfl)
  have check : Active c p s read j := a.write .x14 tag rfl adjacent
  have k : read.regs.get? .x13 = some c.kind := by carryReg
  have v : read.regs.get? .x14 = some tag := by carryReg
  have branch := closedCompare b im j yes check delta equal shape jump even tag k v
  cases choose
  · have untaken : ¬ takeBranch equal c.kind tag := fun h => Bool.noConfusion (decision.mp h)
    rw [if_neg untaken] at branch
    refine ⟨(closedEvent load (testEvent _)).trans (closedEvent branch (branchEvent _)),
      check.fall fall, ?_⟩
    change (fallthrough c.base j read).regs.get? .x13 = _
    carryReg
  · rw [if_pos (decision.mpr rfl)] at branch
    refine ⟨(closedEvent load (testEvent _)).trans (closedEvent branch (branchEvent _)),
      check.jump, ?_⟩
    change (jumpAdvanced c.base j read (sitePC c.base yes)).regs.get? .x13 = _
    carryReg

theorem jumpTo {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (i j : Fin 39) (a : Active c p s t i) (delta : BitVec 21)
    (shape : (siteAt i).scalar = .JAL (delta, .Regidx 0))
    (same : BitVec.ofNat 64 (siteAt i).offset + sign_extend (m := 64) delta =
      BitVec.ofNat 64 (siteAt j).offset)
    (even : (siteAt j).offset % 2 = 0) (event : observe c.base (siteAt i) t = eventAt c i) :
    Segment c p t [eventAt c i] (jumpAdvanced c.base i t (sitePC c.base j)) ∧
      Active c p s (jumpAdvanced c.base i t (sitePC c.base j)) j :=
  ⟨closedEvent (jumpRelative b a.stable (a.image im) i j a.pc delta shape same even) event, a.jump⟩

theorem fitsInWord {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s)
    (tag : c.kind = 24) : c.size ≤ c.quicSize - 24#64 - c.quicUsed ↔ c.enough := by
  have layout := b.valid.quic ((kindNat _ 24 (by decide)).mpr tag)
  have alloc := layout.allocation
  have used := layout.usedBound
  change c.quicSize.toNat = 24 + quicEventCapacity at alloc
  change c.quicUsed.toNat ≤ quicEventCapacity at used
  have geHeader : (24#64 : Address) ≤ c.quicSize := by
    change 24 ≤ c.quicSize.toNat
    omega
  have geUsed : c.quicUsed ≤ c.quicSize - 24#64 := by
    change c.quicUsed.toNat ≤ (c.quicSize - 24#64).toNat
    rw [BitVec.toNat_sub_of_le geHeader]
    change c.quicUsed.toNat ≤ c.quicSize.toNat - 24
    omega
  change c.size.toNat ≤ (c.quicSize - 24#64 - c.quicUsed).toNat ↔ c.enough
  rw [BitVec.toNat_sub_of_le geUsed, BitVec.toNat_sub_of_le geHeader]
  exact (layout.free_room c.size.toNat).symm

theorem execute_bgeu (s : Machine) (pc x y : BitVec 64) (left right : regidx)
    (disp : BitVec 13) (target : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits left).run s = .ok x s)
    (rightRead : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp right left .BGEU).run s =
      .ok (.Retire_Success ()) (if x < y then s else put s .nextPC target) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : x < y
  · have unsigned := BitVec.lt_def.mp take
    have atLeast : ¬ y.toNat ≤ x.toNat := Nat.not_le_of_gt unsigned
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, take, atLeast, destination, branch, zopz0zKzJ_u, Sail.BitVec.toNatInt]
  · have unsigned : ¬ x.toNat < y.toNat := fun h => take (BitVec.lt_def.mpr h)
    have atLeast : y.toNat ≤ x.toNat := Nat.le_of_not_gt unsigned
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, take, atLeast, destination, branch, zopz0zKzJ_u, Sail.BitVec.toNatInt]


theorem testRoom {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 10) (tag : c.kind = 24)
    (free : t.regs.get? .x16 = some (c.quicSize - 24#64 - c.quicUsed))
    (size : t.regs.get? .x14 = some c.size) (enough : c.enough) :
    Segment c p t [eventAt c 10] (jumpAdvanced c.base 10 t (sitePC c.base 13)) := by
  refine closedEvent (site := 10) (closedJump b a.stable (a.image im) 10 a.pc _ ?_) rfl
  intro m st regs
  change (execute_BTYPE (8#13) (.Regidx 14) (.Regidx 16) .BGEU).run m =
    .ok (.Retire_Success ()) (put m .nextPC (sitePC c.base 13))
  rw [execute_bgeu m _ _ _ _ _ (8#13) _
    (readPrepared regs (by decide) a.pc)
    (readR16 m _ (readPrepared regs (by decide) free))
    (readR14 m _ (readPrepared regs (by decide) size))
    (relTarget c.base 10 13 8 (by decide)) (destEven b 13 (by decide)) (b.profile m st).1,
    if_neg (BitVec.not_lt.mpr ((fitsInWord b tag).mpr enough))]

theorem testFull {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 10) (tag : c.kind = 24)
    (free : t.regs.get? .x16 = some (c.quicSize - 24#64 - c.quicUsed))
    (size : t.regs.get? .x14 = some c.size) (enough : ¬ c.enough) :
    Segment c p t [eventAt c 10] (fallthrough c.base 10 t) := by
  refine closedEvent (site := 10) (closedFall b a.stable (a.image im) 10 a.pc ?_) rfl
  intro m st regs
  change (execute_BTYPE (8#13) (.Regidx 14) (.Regidx 16) .BGEU).run m = .ok (.Retire_Success ()) m
  rw [execute_bgeu m _ _ _ _ _ (8#13) _
    (readPrepared regs (by decide) a.pc)
    (readR16 m _ (readPrepared regs (by decide) free))
    (readR14 m _ (readPrepared regs (by decide) size))
    (relTarget c.base 10 13 8 (by decide)) (destEven b 13 (by decide)) (b.profile m st).1,
    if_pos (BitVec.not_le.mp (fun h => enough ((fitsInWord b tag).mp h)))]

end Libp2p.EventRoom.RISCV64
