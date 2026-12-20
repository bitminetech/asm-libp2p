import Proofs.MplexFrameRISCV64Release
import Proofs.MplexFrameRISCV64Parcel
import Proofs.MplexFrameRISCV64Links
import Proofs.MplexFrameSource
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem fillRelease (e : Boundary c p s) (closingFrame : closing c.a.q)
    (data : FrameData c.a m) (hit : MuxEndFrame.matched c.a.q.finish)
    (h : At c p s t (c.base+428)) (tr : Tracked c.a c.frame m (view p t) (fixed c.a.q.finish))
    (t0 : t.regs.get? .x10 = some (c.a.state))
    (t4 : t.regs.get? .x14 = some (c.a.connection))
    (t3 : t.regs.get? .x13 = some (index c.a.q))
    (t5 : t.regs.get? .x15 = some (c.a.row)) :
    ∃ u, Segment c.base c.caller t ((setReleaseEvents c ++ copyConnEvents c) ++ copyStreamEvents c) u ∧
      At c p s u (c.base+532) ∧ Tracked c.a c.frame m (view p u) (body c.a.q.finish) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) := by
  obtain ⟨valid,_,conn,cur,_,live,_⟩ := e.geometry.endFrame closingFrame
  obtain ⟨_,ix,co,_⟩ := valid.active (by rw [live];decide)
  have d := data.release hit
  obtain ⟨a,ra,ha,ma,a0,a3,a4⟩ := setRelease e h t0 t3 t4 t5
    d.rpc.fits (d.rpc.get tr.1) d.proposals.fits (d.proposals.get tr.1)
  rw [← cur,ix] at ma
  have ta : Tracked c.a c.frame m (view p a) (buffers c.a.q.finish) := (remember e (remember e (remember e tr 88 (StreamFree.index c.a.q.finish.kill.free) (by decide) (by decide) (by decide)) 72 (c.a.q.finish.kill.free.rpc.offset) (by decide) (by decide) (by decide)) 80 (c.a.q.finish.kill.free.proposals.offset) (by decide) (by decide) (by decide)).move ma
  obtain ⟨b,rb,hb,mb,b0,b3⟩ := copyConn e ha a0 a3 a4
    (by rw [← conn]; exact ta.read 48 _ rfl)
    d.live.fits (d.live.get ta.1) d.cursor.fits (d.cursor.get ta.1)
  rw [← conn,co] at mb
  have tb : Tracked c.a c.frame m (view p b) (counts c.a.q.finish) := (remember e (remember e (remember e (remember e ta 96 (word (StreamFree.conn c.a.q.finish.kill.free)) (by decide) (by decide) (by decide)) 104 (word (StreamFree.conn c.a.q.finish.kill.free) + 1520) (by decide) (by decide) (by decide)) 176 (c.a.q.finish.kill.free.live) (by decide) (by decide) (by decide)) 184 (c.a.q.finish.kill.free.cursor) (by decide) (by decide) (by decide)).move mb
  obtain ⟨u,ru,hu,mu,u0,u3⟩ := copyStream e hb b0 b3
    d.flags.fits (d.flags.get tb.1) d.tail.fits (d.tail.get tb.1) d.bytes.fits (d.bytes.get tb.1) data.header.fits (data.header.get tb.1)
  rw [generationBits _ data.width] at mu
  refine ⟨u,(ra.append rb).append ru,hu,?_,u0,u3⟩
  apply Tracked.move (remember e (remember e (remember e (remember e (remember e tb 128 (c.a.q.finish.kill.free.reset.flags) (by decide) (by decide) (by decide)) 136 (c.a.q.finish.kill.free.tail) (by decide) (by decide) (by decide)) 144 (c.a.q.finish.kill.free.bytes) (by decide) (by decide) (by decide)) 152 (c.a.q.finish.kill.free.generation) (by decide) (by decide) (by decide)) 192 (c.a.q.finish.kill.free.current) (by decide) (by decide) (by decide))
  rw [valid.cleared hit]
  exact mu

end Libp2p.MplexFrame.RISCV64
