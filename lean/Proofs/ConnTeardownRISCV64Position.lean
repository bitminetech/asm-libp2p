import Proofs.ConnTeardownRISCV64Scan
import Proofs.ConnTeardownRISCV64Streams
import Proofs.ConnTeardownRISCV64Branch0
import Proofs.ConnTeardownRISCV64Parcel
import Proofs.ConnTeardownPack
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : StreamKill.Request}

theorem position (e : Boundary c p s) (member : Member c.a.q r)
    (h : At c p s t (c.base+40))
    (d : StreamData c.a r (view p t).read64) :
    ∃ u, Segment c.base c.caller t (readHeadEvents c ++ emptyEvents c ++ tablesEvents c ++ streamOffsetEvents c ++ streamPointerEvents c) u ∧
    At c p s u (c.base+92) ∧ Tracked c.a c.frame (view p t) (view p u) (positioned c.a r) ∧
    u.regs.get? .x10 = some (c.a.state) ∧
    u.regs.get? .x13 = some (c.a.stream r) ∧
    u.regs.get? .x14 = some (c.a.connection) ∧
    u.regs.get? .x15 = some (word r.free.streams) := by
  obtain ⟨a,ra,ha,ma,a0,a3,a4⟩ := readHead e h d.first
  obtain ⟨b,rb,hb,mb,b0,b3,b4⟩ := emptyNo e ha a3 member.present
  obtain ⟨d1,rc,hc,mc,c0,c3,c4,c5⟩ := tables (r:=r) e hb (b0.trans a0) (b3.trans a3) (b4.trans a4)
    (by rw [mb,ma]; exact d.streams)
  obtain ⟨d2,rd,hd,md,d0,d3,d4,d5⟩ := streamOffset (r:=r) e hc c0 c3 c4 c5
  have atSlot := d3.trans (congrArg some ((BitVec.add_comm _ _).trans member.slot))
  obtain ⟨d3,re,he,me,e0,e3,e4,e5⟩ := streamPointer (r:=r) e hd d0 atSlot d4 d5
  have tr := Tracked.move (Tracked.start c.a c.frame (view p t)) (mb.trans ma)
  have tc := Tracked.move (remember e tr 88 (StreamFree.index r.free) (by decide) (by decide) (by decide)) mc
  have td := Tracked.move tc md
  exact ⟨d3,(ra.append (rb.append (rc.append (rd.append re)))),he,Tracked.move (remember e td 64 (StreamKill.slot r) (by decide) (by decide) (by decide)) me,
    e0,e3.trans (congrArg some (BitVec.add_comm _ _)),e4,e5⟩

theorem leaveLoop (e : Boundary c p s) (h : At c p s t (c.base+40))
    (done : (view p t).read64 (c.a.connection+1520) = -1) :
    ∃ u, Segment c.base c.caller t (readHeadEvents c ++ emptyEvents c) u ∧
    At c p s u (c.base+360) ∧ (view p u) = (view p t) ∧
    u.regs.get? .x10 = some (c.a.state) ∧ u.regs.get? .x14 = some (c.a.connection) := by
  obtain ⟨a,ra,ha,ma,a0,a3,a4⟩ := readHead e h done
  obtain ⟨b,rb,hb,mb,b0,b4⟩ := emptyYes e ha a3 rfl
  exact ⟨b,ra.append rb,hb,mb.trans ma,b0.trans a0,b4.trans a4⟩


end Libp2p.ConnTeardown.RISCV64
