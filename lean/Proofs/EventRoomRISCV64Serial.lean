import Proofs.EventRoomRISCV64Compute

namespace Libp2p.EventRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

def resultWord (c : Call) : Address := BitVec.ofNat 64 (bytesNeeded c.fields)

def finishContract (c : Call) (p : Placement) (s t : Machine) (prefixSites : List (Fin 39)) : Prop :=
  ∃ final, Segment c p t ((prefixSites ++ [36, 37, 38]).map (eventAt c)) final ∧
    Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.regs.get? .PC = some c.stop ∧
    final.mem = (resultState c p s).mem

theorem finishPath {c : Call} {p : Placement} {s t u : Machine} {prefixSites : List (Fin 39)}
    (front : Segment c p t (prefixSites.map (eventAt c)) u)
    (b : Boundary c p s) (a : Active c p s u 36) (im : ImageMapped (p.view s) c.base)
    (v : u.regs.get? .x16 = some (resultWord c)) :
    finishContract c p s t prefixSites := by
  have out : u.regs.get? .x12 = some c.output :=
    (a.stable.1.registers .x12 rfl).trans b.initialOutput
  obtain ⟨final, rest, stable, status, pc, memory⟩ := writeResult b a im (resultWord c) out v
  exact ⟨final, by simpa only [List.map_append] using front.trans rest, stable, status, pc, memory⟩

theorem scaledReceived {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 17) (im : ImageMapped (p.view s) c.base)
    (tag : c.kind = 4) :
    finishContract c p s t [17, 18, 19, 20] := by
  have input : t.regs.get? .x11 = some c.input := (a.stable.1.registers .x11 rfl).trans b.initialInput
  obtain ⟨loaded, a18⟩ := readReceived b im a input tag
  obtain ⟨shifted, a19⟩ := computeShift b im 18 19 a18 c.count
    (by carryReg) rfl (by decide) rfl
  obtain ⟨added, a20⟩ := computeAdd b im 19 20 a19 (c.count <<< (4 : Nat)) 64
    (by carryReg) rfl (by decide) rfl
  obtain ⟨jumped, a36⟩ := jumpTo b im 20 36 a20 46 rfl (by decide) (by decide) rfl
  have result : (c.count <<< (4 : Nat)) + 64#64 = resultWord c := by
    rw [scaledWord]
    have kind := (kindNat _ 4 (by decide)).mpr tag
    simp [resultWord, Call.fields, bytesNeeded, kind]
  apply finishPath (loaded.trans (shifted.trans (added.trans jumped))) b a36 im
  rw [← result]
  rw [readJumped _ _ _ _ _ (by decide) (by decide)]
  carryReg

theorem scaledPeers {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 23) (im : ImageMapped (p.view s) c.base)
    (tag : c.kind = 21) (state : t.regs.get? .x10 = some c.state) :
    finishContract c p s t [23, 24, 25, 26] := by
  obtain ⟨loaded, a24⟩ := readPeers b im a state tag
  obtain ⟨shifted, a25⟩ := computeShift b im 24 25 a24 c.peers
    (by carryReg) rfl (by decide) rfl
  obtain ⟨added, a26⟩ := computeAdd b im 25 26 a25 (c.peers <<< (4 : Nat)) 288
    (by carryReg) rfl (by decide) rfl
  obtain ⟨jumped, a36⟩ := jumpTo b im 26 36 a26 28 rfl (by decide) (by decide) rfl
  have result : (c.peers <<< (4 : Nat)) + 288#64 = resultWord c := by
    rw [scaledWord]
    have kind := (kindNat _ 21 (by decide)).mpr tag
    simp [resultWord, Call.fields, bytesNeeded, kind, partialBase]
  apply finishPath (loaded.trans (shifted.trans (added.trans jumped))) b a36 im
  rw [← result]
  rw [readJumped _ _ _ _ _ (by decide) (by decide)]
  carryReg


theorem fixed {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 35) (im : ImageMapped (p.view s) c.base)
    (value : resultWord c = 16384#64) : finishContract c p s t [35] := by
  obtain ⟨move, a36⟩ := liftIntoX16 b im a
  apply finishPath move b a36 im
  rw [value]
  carryReg

theorem defaultCase {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 33) (im : ImageMapped (p.view s) c.base)
    (value : resultWord c = 1024#64) : finishContract c p s t [33, 34] := by
  obtain ⟨move, a34⟩ := pushLiteral b im 33 34 a 1024 1024#64 rfl rfl (by decide) rfl
  obtain ⟨jumped, a36⟩ := jumpTo b im 34 36 a34 4 rfl (by decide) (by decide) rfl
  apply finishPath (move.trans jumped) b a36 im
  rw [value, readJumped _ _ _ _ _ (by decide) (by decide)]
  carryReg

theorem datagram {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 3) (im : ImageMapped (p.view s) c.base)
    (tag : c.kind = 24) (state : t.regs.get? .x10 = some c.state) :
    finishContract c p s t
      ([3, 4, 5, 6, 7, 8, 9, 10] ++ if c.enough then [13, 14] else [11, 12]) := by
  have input : t.regs.get? .x11 = some c.input := (a.stable.1.registers .x11 rfl).trans b.initialInput
  let t4 := writeAdvanced c.base 3 t .x14 c.size
  obtain ⟨len, a4⟩ := readSize b im a input tag
  have state4 : t4.regs.get? .x10 = some c.state := by carryReg
  let t5 := writeAdvanced c.base 4 t4 .x15 c.quicOffset
  obtain ⟨offset, a5⟩ := readQueueOffset b im a4 state4 tag
  have state5 : t5.regs.get? .x10 = some c.state := by carryReg
  let t6 := writeAdvanced c.base 5 t5 .x15 c.queue
  obtain ⟨ptr, a6⟩ := computeQueue b im a5 state5 (by carryReg)
  let t7 := writeAdvanced c.base 6 t6 .x16 c.quicSize
  obtain ⟨total, a7⟩ := readQueueSize b im a6 (by carryReg) tag
  let t8 := writeAdvanced c.base 7 t7 .x16 (c.quicSize + sign_extend (m := 64) (-24#12))
  obtain ⟨capacity, a8⟩ := computeAdd b im 7 8 a7 c.quicSize (-24) (by carryReg) rfl (by decide) rfl
  have ptr7 : t7.regs.get? .x15 = some c.queue := by
    rw [readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    carryReg
  have ptr8 : t8.regs.get? .x15 =
      some c.queue := by carryReg
  let t9 := writeAdvanced c.base 8 t8 .x17 c.quicUsed
  obtain ⟨occupied, a9⟩ := readQueueUsed b im a8 ptr8 tag
  have capacity9 : t9.regs.get? .x16 =
      some (c.quicSize - 24#64) := by
    rw [readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [readAdvancedSame _ _ _ _ _ (by decide), BitVec.sub_eq_add_neg]
    rfl
  let t10 := writeAdvanced c.base 9 t9 .x16 (c.quicSize - 24#64 - c.quicUsed)
  obtain ⟨free, a10⟩ := computeFree b im a9 capacity9 (by carryReg)
  have length := len.trans (offset.trans (ptr.trans (total.trans (capacity.trans (occupied.trans free)))))
  have preserveSize {m : Machine} (ok : m.regs.get? .x14 = some c.size) (i : Fin 39)
      (r : Register) (v : RegisterType r) (different : .x14 ≠ r) :
      (writeAdvanced c.base i m r v).regs.get? .x14 = some c.size := by
    rw [readAdvancedOther _ _ _ _ _ _ (by decide) (by decide) (Ne.symm different)]
    exact ok
  have size4 : t4.regs.get? .x14 = some c.size := by carryReg
  have size10 : t10.regs.get? .x14 = some c.size :=
    preserveSize (preserveSize (preserveSize (preserveSize (preserveSize
      (preserveSize size4 4 .x15 c.quicOffset (by decide)) 5 .x15 c.queue (by decide))
      6 .x16 c.quicSize (by decide)) 7 .x16 _ (by decide))
      8 .x17 c.quicUsed (by decide)) 9 .x16 _ (by decide)
  have datagramResult := datagramFits (events := b.valid.quic ((kindNat _ 24 (by decide)).mpr tag))
    ((kindNat _ 24 (by decide)).mpr tag)
  by_cases enough : c.enough
  · have branch := testRoom b im a10 tag (by carryReg) size10 enough
    have a13 : Active c p s _ 13 := a10.jump
    obtain ⟨move, a14⟩ := pushLiteral b im 13 14 a13 0 0#64 rfl rfl (by decide) rfl
    obtain ⟨jumped, a36⟩ := jumpTo b im 14 36 a14 64 rfl (by decide) (by decide) rfl
    rw [if_pos enough]
    apply finishPath (length.trans (branch.trans (move.trans jumped))) b a36 im
    have h := (b.valid.quic ((kindNat _ 24 (by decide)).mpr tag)).free_room c.size.toNat
    have sum := h.mp enough
    change c.fields.size ≤ c.fields.quicSize - byteListHeader - c.fields.quicUsed at sum
    unfold resultWord
    rw [← datagramResult, if_pos sum]
    rw [readJumped _ _ _ _ _ (by decide) (by decide)]
    carryReg
  · have branch := testFull b im a10 tag (by carryReg) size10 enough
    have a11 : Active c p s _ 11 := a10.fall (by decide)
    obtain ⟨move, a12⟩ := pushLiteral b im 11 12 a11 (-1) (-1#64) rfl rfl (by decide) rfl
    obtain ⟨jumped, a36⟩ := jumpTo b im 12 36 a12 68 rfl (by decide) (by decide) rfl
    rw [if_neg enough]
    apply finishPath (length.trans (branch.trans (move.trans jumped))) b a36 im
    have h := (b.valid.quic ((kindNat _ 24 (by decide)).mpr tag)).free_room c.size.toNat
    have reject : ¬ c.fields.size ≤ c.fields.quicSize - byteListHeader - c.fields.quicUsed :=
      fun fit => enough (h.mpr fit)
    unfold resultWord
    rw [← datagramResult, if_neg reject]
    rw [readJumped _ _ _ _ _ (by decide) (by decide)]
    carryReg

end Libp2p.EventRoom.RISCV64
