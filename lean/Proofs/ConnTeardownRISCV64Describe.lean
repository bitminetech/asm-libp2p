import Proofs.ConnTeardownRISCV64Metadata
import Proofs.ConnTeardownRISCV64Handle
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

theorem description (e : Boundary c p s) (member : Member c.a.q r)
    (data : ∀ n, Untouched c.a m n → StreamData c.a r n.read64)
    (h : At c p s t (c.base+92)) (tr : Tracked c.a c.frame m (view p t) (positioned c.a r))
    (j0 : t.regs.get? .x10 = some (c.a.state))
    (j3 : t.regs.get? .x13 = some (c.a.stream r))
    (j4 : t.regs.get? .x14 = some (c.a.connection))
    (j5 : t.regs.get? .x15 = some (word r.free.streams)) :
    ∃ u, Segment c.base c.caller t (allocationsEvents c r ++ ownerEvents c ++ countsEvents c ++ metadataEvents c r ++ queueEvents c r) u ∧
    At c p s u (c.base+172) ∧ Tracked c.a c.frame m (view p u) (described c.a r) ∧
    u.regs.get? .x10 = some (c.a.state) ∧
    u.regs.get? .x13 = some (c.a.stream r) ∧
    u.regs.get? .x14 = some (c.a.connection) ∧
    u.regs.get? .x15 = some (word r.free.streams) := by
  obtain ⟨t1,r1,h1,m1,u2_0,u2_3,u2_4,u2_5⟩ := allocations (r:=r) e member h j0 j3 j4 j5
    (data (view p t) tr.1).rpc (data (view p t) tr.1).proposals
  have tr1 := Tracked.move (remember e (remember e tr 72 (r.free.rpc.offset) (by decide) (by decide) (by decide)) 80 (r.free.proposals.offset) (by decide) (by decide) (by decide)) m1
  obtain ⟨t2,r2,h2,m2,u3_0,u3_3,u3_4,u3_5⟩ := owner (r:=r) e  h1 u2_0 u2_3 u2_4 u2_5
  have tr2 := Tracked.move (remember e (remember e tr1 96 (word (conn c.a.q)) (by decide) (by decide) (by decide)) 104 ((word (conn c.a.q)+1520)) (by decide) (by decide) (by decide)) m2
  obtain ⟨t3,r3,h3,m3,u4_0,u4_3,u4_4,u4_5⟩ := counts (r:=r) e  h2 u3_0 u3_3 u3_4 u3_5
    (data (view p t2) tr2.1).live (data (view p t2) tr2.1).cursor
  have tr3 := Tracked.move (remember e (remember e tr2 176 (r.free.live) (by decide) (by decide) (by decide)) 184 (r.free.cursor) (by decide) (by decide) (by decide)) m3
  obtain ⟨t4,r4,h4,m4,u5_0,u5_3,u5_4,u5_5⟩ := metadata (r:=r) e member h3 u4_0 u4_3 u4_4 u4_5
    (data (view p t3) tr3.1).current (data (view p t3) tr3.1).flags
  have tr4 := Tracked.move (remember e (remember e tr3 192 (r.free.current) (by decide) (by decide) (by decide)) 128 (r.reset.flags) (by decide) (by decide) (by decide)) m4
  obtain ⟨t5,r5,h5,m5,u6_0,u6_3,u6_4,u6_5⟩ := queue (r:=r) e member h4 u5_0 u5_3 u5_4 u5_5
    (data (view p t4) tr4.1).tail (data (view p t4) tr4.1).bytes
  have tr5 := Tracked.move (remember e (remember e tr4 136 (r.free.tail) (by decide) (by decide) (by decide)) 144 (r.free.bytes) (by decide) (by decide) (by decide)) m5
  exact ⟨t5,(r1.append (r2.append (r3.append (r4.append r5)))),h5,tr5,u6_0,u6_3,u6_4,u6_5⟩

theorem identityFields (e : Boundary c p s) (member : Member c.a.q r)
    (data : ∀ n, Untouched c.a m n → StreamData c.a r n.read64)
    (h : At c p s t (c.base+172)) (tr : Tracked c.a c.frame m (view p t) (described c.a r))
    (j0 : t.regs.get? .x10 = some (c.a.state))
    (j3 : t.regs.get? .x13 = some (c.a.stream r))
    (j5 : t.regs.get? .x15 = some (word r.free.streams)) :
    ∃ u, Segment c.base c.caller t (generationEvents c r ++ stampEvents c ++ linksEvents c r) u ∧
    At c p s u (c.base+232) ∧ Tracked c.a c.frame m (view p u) (primed c.a r) ∧
    u.regs.get? .x10 = some (c.a.state) ∧
    u.regs.get? .x13 = some (c.a.stream r) ∧
    u.regs.get? .x15 = some (word r.free.streams) ∧
    u.regs.get? .x17 = some (r.free.next) := by
  obtain ⟨a,ra,ha,ma,a0,a3,a5,a6,a7⟩ := generation e member h j0 j3 j5
    (data _ tr.1).header (tr.read 88 _ (by rfl))
  have ta := Tracked.move tr ma
  obtain ⟨b,rb,hb,mb,b0,b3,b5⟩ := stamp (r:=r) e ha a0 a3 a5 a6 (a7.trans (congrArg some (streamHandle r)))
  rw [member.generation] at mb
  have tb := Tracked.move (remember e (remember e (remember e ta 224 (r.handle) (by decide) (by decide) (by decide)) 152 (r.free.generation) (by decide) (by decide) (by decide)) 232 (7) (by decide) (by decide) (by decide)) mb
  obtain ⟨d,rd,hd,md,d0,d3,d5,d7⟩ := links e member hb b0 b3 b5 (data _ tb.1).next
  have tc := Tracked.move (remember e (remember e (remember e tb 168 ((-1)) (by decide) (by decide) (by decide)) 160 (r.free.next) (by decide) (by decide) (by decide)) 112 (0) (by decide) (by decide) (by decide)) md
  exact ⟨d,ra.append (rb.append rd),hd,tc,d0,d3,d5,d7⟩


end Libp2p.ConnTeardown.RISCV64
