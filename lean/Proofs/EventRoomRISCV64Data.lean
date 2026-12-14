import Proofs.EventRoomRISCV64Control

namespace Libp2p.EventRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord patchWord_mem_congr)
open ShellSize.RISCV64 (execute_addi execute_lui)

set_option linter.unusedSimpArgs false

theorem kindNat (value : Address) (natural : Nat) (bound : natural < 2^64) :
    value.toNat = natural ↔ value = BitVec.ofNat 64 natural := by
  constructor
  · intro tag
    exact (BitVec.ofNat_toNat 64 value).symm.trans (congrArg (BitVec.ofNat 64) tag)
  · intro valueEq
    rw [valueEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem stateGrant {c : Call} (offset : Nat) (aligned : offset % 8 = 0)
    (fit : offset + 8 ≤ c.stateSize.toNat) : Readable c (atByte c.state offset) 8 :=
  ⟨rfl, offset, aligned, .inl ⟨rfl, fit⟩⟩

theorem inputGrant {c : Call} (offset : Nat) (aligned : offset % 8 = 0)
    (fit : offset + 8 ≤ c.size.toNat) : Readable c (atByte c.input offset) 8 :=
  ⟨rfl, offset, aligned, .inr ⟨rfl, fit⟩⟩

theorem queueGrant {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s)
    (kind : c.kind = 24) (offset : Nat) (aligned : offset % 8 = 0)
    (fits : offset + 8 ≤ 24) : Readable c (atByte c.queue offset) 8 := by
  have valid := b.valid.quic ((kindNat _ 24 (by decide)).mpr kind)
  have bound := valid.reads_fit.2
  have congruence : (c.quicOffset.toNat + offset) % 8 = 0 := by
    have alignedQueue := valid.aligned
    rw [Nat.add_mod, alignedQueue, aligned]
  have grant := stateGrant (c := c) (c.quicOffset.toNat + offset) congruence
    (show c.quicOffset.toNat + offset + 8 ≤ c.stateSize.toNat by
      unfold byteListHeader at bound
      omega)
  simpa only [atByte, Call.queue, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc] using grant


theorem readKind {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 0) (ptr : t.regs.get? .x11 = some c.input) :
    Segment c p t [eventAt c 0] (writeAdvanced c.base 0 t .x13 c.kind) ∧
      Active c p s (writeAdvanced c.base 0 t .x13 c.kind) 1 := by
  have data : mappedBytes (p.view t) (c.input + 8) 8 = c.kind := by
    rw [MemStable.view a.mem]
    exact b.kindValue
  have step : ClosedSingle c p 0 t (writeAdvanced c.base 0 t .x13 c.kind) := by
    apply closedLoad b a.stable (a.image im) 0 a.pc 8 (.Regidx 11) (.Regidx 13) .x13 (by decide)
      rfl (c.input) (c.input + 8) rfl
      (inputGrant 8 (by decide) b.valid.event.header) c.kind data c.kind
    · intro m regs
      exact readR11 m _ (readPrepared regs (by decide) ptr)
    · intro m
      rfl
  refine ⟨closedEvent step ?_, a.write .x13 c.kind rfl (by decide)⟩
  change Observation.mk _ _ ((t.regs.get? .x11).map _) = _
  rw [ptr]
  rfl

theorem readSize {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 3) (ptr : t.regs.get? .x11 = some c.input) (tag : c.kind = 24) :
    Segment c p t [eventAt c 3] (writeAdvanced c.base 3 t .x14 c.size) ∧
      Active c p s (writeAdvanced c.base 3 t .x14 c.size) 4 := by
  have data : mappedBytes (p.view t) (c.input) 8 = c.size := by
    rw [MemStable.view a.mem]
    exact b.sizeValue tag
  have step : ClosedSingle c p 3 t (writeAdvanced c.base 3 t .x14 c.size) := by
    apply closedLoad b a.stable (a.image im) 3 a.pc 0 (.Regidx 11) (.Regidx 14) .x14 (by decide)
      rfl (c.input) (c.input) (BitVec.add_zero _)
      (by simpa [atByte, BitVec.add_zero] using (inputGrant (c := c) 0 (by decide) (by have header : 16 ≤ c.size.toNat := b.valid.event.header; omega))) c.size data c.size
    · intro m regs
      exact readR11 m _ (readPrepared regs (by decide) ptr)
    · intro m
      rfl
  refine ⟨closedEvent step ?_, a.write .x14 c.size rfl (by decide)⟩
  change Observation.mk _ _ ((t.regs.get? .x11).map _) = _
  rw [ptr]
  rfl

theorem readQueueOffset {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 4) (ptr : t.regs.get? .x10 = some c.state) (tag : c.kind = 24) :
    Segment c p t [eventAt c 4] (writeAdvanced c.base 4 t .x15 c.quicOffset) ∧
      Active c p s (writeAdvanced c.base 4 t .x15 c.quicOffset) 5 := by
  have data : mappedBytes (p.view t) (c.state + 1504) 8 = c.quicOffset := by
    rw [MemStable.view a.mem]
    exact b.quicOffsetValue tag
  have step : ClosedSingle c p 4 t (writeAdvanced c.base 4 t .x15 c.quicOffset) := by
    apply closedLoad b a.stable (a.image im) 4 a.pc 1504 (.Regidx 10) (.Regidx 15) .x15 (by decide)
      rfl (c.state) (c.state + 1504) rfl
      (stateGrant 1504 (by decide) (by have := b.valid.fixed; unfold stateFixed at this; omega)) c.quicOffset data c.quicOffset
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) ptr)
    · intro m
      rfl
  refine ⟨closedEvent step ?_, a.write .x15 c.quicOffset rfl (by decide)⟩
  change Observation.mk _ _ ((t.regs.get? .x10).map _) = _
  rw [ptr]
  rfl

theorem readQueueSize {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 6) (ptr : t.regs.get? .x15 = some c.queue) (tag : c.kind = 24) :
    Segment c p t [eventAt c 6] (writeAdvanced c.base 6 t .x16 c.quicSize) ∧
      Active c p s (writeAdvanced c.base 6 t .x16 c.quicSize) 7 := by
  have data : mappedBytes (p.view t) (c.queue) 8 = c.quicSize := by
    rw [MemStable.view a.mem]
    exact b.quicSizeValue tag
  have step : ClosedSingle c p 6 t (writeAdvanced c.base 6 t .x16 c.quicSize) := by
    apply closedLoad b a.stable (a.image im) 6 a.pc 0 (.Regidx 15) (.Regidx 16) .x16 (by decide)
      rfl (c.queue) (c.queue) (BitVec.add_zero _)
      (by simpa [atByte, BitVec.add_zero] using queueGrant b tag 0 (by decide) (by decide)) c.quicSize data c.quicSize
    · intro m regs
      exact readR15 m _ (readPrepared regs (by decide) ptr)
    · intro m
      rfl
  refine ⟨closedEvent step ?_, a.write .x16 c.quicSize rfl (by decide)⟩
  change Observation.mk _ _ ((t.regs.get? .x15).map _) = _
  rw [ptr]
  rfl

theorem readQueueUsed {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 8) (ptr : t.regs.get? .x15 = some c.queue) (tag : c.kind = 24) :
    Segment c p t [eventAt c 8] (writeAdvanced c.base 8 t .x17 c.quicUsed) ∧
      Active c p s (writeAdvanced c.base 8 t .x17 c.quicUsed) 9 := by
  have data : mappedBytes (p.view t) (c.queue + 16) 8 = c.quicUsed := by
    rw [MemStable.view a.mem]
    exact b.quicUsedValue tag
  have step : ClosedSingle c p 8 t (writeAdvanced c.base 8 t .x17 c.quicUsed) := by
    apply closedLoad b a.stable (a.image im) 8 a.pc 16 (.Regidx 15) (.Regidx 17) .x17 (by decide)
      rfl (c.queue) (c.queue + 16) rfl
      (queueGrant b tag 16 (by decide) (by decide)) c.quicUsed data c.quicUsed
    · intro m regs
      exact readR15 m _ (readPrepared regs (by decide) ptr)
    · intro m
      rfl
  refine ⟨closedEvent step ?_, a.write .x17 c.quicUsed rfl (by decide)⟩
  change Observation.mk _ _ ((t.regs.get? .x15).map _) = _
  rw [ptr]
  rfl

theorem readReceived {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 17) (ptr : t.regs.get? .x11 = some c.input) (tag : c.kind = 4) :
    Segment c p t [eventAt c 17] (writeAdvanced c.base 17 t .x16 c.count) ∧
      Active c p s (writeAdvanced c.base 17 t .x16 c.count) 18 := by
  have data : mappedBytes (p.view t) (c.input + 24) 8 = c.count := by
    rw [MemStable.view a.mem]
    exact b.receivedValue tag
  have step : ClosedSingle c p 17 t (writeAdvanced c.base 17 t .x16 c.count) := by
    apply closedLoad b a.stable (a.image im) 17 a.pc 24 (.Regidx 11) (.Regidx 16) .x16 (by decide)
      rfl (c.input) (c.input + 24) rfl
      (inputGrant 24 (by decide) (by
        have fit := (b.valid.event.received ((kindNat _ 4 (by decide)).mpr tag)).1
        change 32 + c.count.toNat ≤ c.size.toNat at fit
        omega)) c.count data c.count
    · intro m regs
      exact readR11 m _ (readPrepared regs (by decide) ptr)
    · intro m
      rfl
  refine ⟨closedEvent step ?_, a.write .x16 c.count rfl (by decide)⟩
  change Observation.mk _ _ ((t.regs.get? .x11).map _) = _
  rw [ptr]
  rfl

theorem readPeers {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (im : ImageMapped (p.view s) c.base)
    (a : Active c p s t 23) (ptr : t.regs.get? .x10 = some c.state) (tag : c.kind = 21) :
    Segment c p t [eventAt c 23] (writeAdvanced c.base 23 t .x16 c.peers) ∧
      Active c p s (writeAdvanced c.base 23 t .x16 c.peers) 24 := by
  have data : mappedBytes (p.view t) (c.state + 1336) 8 = c.peers := by
    rw [MemStable.view a.mem]
    exact b.peersValue tag
  have step : ClosedSingle c p 23 t (writeAdvanced c.base 23 t .x16 c.peers) := by
    apply closedLoad b a.stable (a.image im) 23 a.pc 1336 (.Regidx 10) (.Regidx 16) .x16 (by decide)
      rfl (c.state) (c.state + 1336) rfl
      (stateGrant 1336 (by decide) (by have := b.valid.fixed; unfold stateFixed at this; omega)) c.peers data c.peers
    · intro m regs
      exact readR10 m _ (readPrepared regs (by decide) ptr)
    · intro m
      rfl
  refine ⟨closedEvent step ?_, a.write .x16 c.peers rfl (by decide)⟩
  change Observation.mk _ _ ((t.regs.get? .x10).map _) = _
  rw [ptr]
  rfl
theorem lastTwo {c : Call} {p : Placement} {s t : Machine} (b : Boundary c p s)
    (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 37)) :
    ∃ final, Segment c p t [eventAt c 37, eventAt c 38] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.regs.get? .PC = some c.stop ∧ final.mem = t.mem := by
  let zeroed := writeAdvanced c.base 37 t .x10 0#64
  have zeroStep : ClosedSingle c p 37 t zeroed := by
    apply closedWrite b stable loaded 37 pc .x10 0 (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  have stableZero := stable_write stable c.base 37 .x10 0 (by decide)
  have imageZero : ImageMapped (p.view zeroed) c.base := imageAfterWrite 37 .x10 0 loaded
  have pc21 : zeroed.regs.get? .PC = some (sitePC c.base 38) := pc_after 37 38 t .x10 0 (by decide)
  let final := jumpAdvanced c.base 38 zeroed c.stop
  have returnStep : ClosedSingle c p 38 zeroed final := by
    apply closedJump b stableZero imageZero 38 pc21 c.stop
    intro m stablePrepared regs
    have link := (stablePrepared.1.registers .x1 rfl).trans b.initialReturn
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 38) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 38)
      link next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2⟩
  refine ⟨final, (closedEvent zeroStep rfl).trans (closedEvent returnStep rfl),
    stable_branch stableZero c.base 38 c.stop, ?_, read_put _ _ _, rfl⟩
  have state : zeroed.regs.get? .x10 = some 0#64 := by carryReg
  carryReg

theorem writeResult {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 36) (im : ImageMapped (p.view s) c.base)
    (v : Address) (out : t.regs.get? .x12 = some c.output)
    (val : t.regs.get? .x16 = some v) :
    ∃ final, Segment c p t [eventAt c 36, eventAt c 37, eventAt c 38] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.regs.get? .PC = some c.stop ∧ final.mem = (patchWord s (p.physical c.output) v).mem := by
  let w := storedOutput c.base (p.physical c.output) v 36 t
  have store : ClosedSingle c p 36 t w := by
    apply closedOutput b a.stable (a.image im) 36 a.pc (.Regidx 16) (.Regidx 12) 0 rfl c.output
      (BitVec.add_zero _) v
    · intro m regs
      exact readR12 m _ (readPrepared regs (by decide) out)
    · intro m regs
      exact readR16 m _ (readPrepared regs (by decide) val)
  have event : observe c.base (siteAt 36) t = eventAt c 36 := by
    change Observation.mk _ _ ((t.regs.get? .x12).map _) = _
    rw [out]
    rfl
  have stableOut : Stable p s w := (stable_patch_output b (a.stable.put .nextPC _ rfl) v).put .PC _ rfl
  have imOut : ImageMapped (p.view w) c.base := image_patched_output b (a.image im) v
  have pc20 : w.regs.get? .PC = some (sitePC c.base 37) := by
    rw [← next_pc c.base 36 37 (by decide)]
    exact read_put _ _ _
  obtain ⟨final, rest, fs, status, returned, memory⟩ := lastTwo b stableOut imOut pc20
  refine ⟨final, (closedEvent store event).trans rest, fs, status, returned, ?_⟩
  rw [memory]
  exact patchWord_mem_congr _ _ _ _ a.mem


end Libp2p.EventRoom.RISCV64
