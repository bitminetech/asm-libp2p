import Proofs.StreamAppendRISCV64Steps

namespace Libp2p.StreamAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def oldCount (i : Input) : Word := BitVec.ofNat 64 (pending i.queue)
def incomingLength (i : Input) : Word := BitVec.ofNat 64 i.incoming.length

inductive PrefixPath (c : Call) (p : Placement) : List QEvent.RISCV64.Observation → Machine → Machine → Prop
  | done (s : Machine) : PrefixPath c p [] s s
  | next : ClosedSingle c p event s t → PrefixPath c p events t u → PrefixPath c p (event :: events) s u

structure PrefixResult (c : Call) (p : Placement) (s t : Machine) : Prop where
  run : PrefixPath c p ([0,1,2,3,4,5,6,7].map (expectedEvent c)) s t
  pc : t.regs.get? .PC = some (sitePC c 8)
  stable : Stable p s t
  memory : t.mem = s.mem
  state : t.regs.get? .x10 = some c.input.state
  offset : t.regs.get? .x11 = some c.input.incoming.offset
  slot : t.regs.get? .x12 = some c.input.slot
  tail : t.regs.get? .x13 = some (last c.input.queue)
  sentinel : t.regs.get? .x14 = some noneOffset
  length : t.regs.get? .x15 = some (incomingLength c.input)
  count : t.regs.get? .x16 = some (oldCount c.input)

theorem runPrefix {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    ∃ t, PrefixResult c p s t := by
  let i := c.input
  let a0 := s
  let a1 := advance c 0 a0 .x12 (i.stream)
  let a2 := advance c 1 a1 .x11 (i.incoming.offset)
  let a3 := advance c 2 a2 .x12 (i.slot)
  let a4 := advance c 3 a3 .x15 (i.state + i.incoming.offset)
  let a5 := advance c 4 a4 .x13 (last i.queue)
  let a6 := advance c 5 a5 .x16 (oldCount i)
  let a7 := advance c 6 a6 .x15 (incomingLength i)
  let a8 := advance c 7 a7 .x14 (noneOffset)

  have slotAlign : i.slot.toNat % 8 = 0 :=
    QEvent.RISCV64.aligned_sum _ _ 8 (by decide) e.wellFormed.aligned.1 e.wellFormed.aligned.2.2
  have chunkAlign : (i.state + i.incoming.offset).toNat % 8 = 0 :=
    QEvent.RISCV64.aligned_sum _ _ 8 (by decide) e.wellFormed.aligned.1
      (e.wellFormed.live i.incoming (by simp [i])).2.2.2.1
  have alignedAt (a : Word) (n : Nat) (h : a.toNat % 8 = 0) (k : (BitVec.ofNat 64 n).toNat % 8 = 0) :
      (address a n).toNat % 8 = 0 := QEvent.RISCV64.aligned_sum _ _ 8 (by decide) h k
  have live0 : Stable p s a0 := Stable.refl p s
  have pc0 : a0.regs.get? .PC = some (sitePC c 0) := by
    change s.regs.get? .PC = some (c.base + 0#64)
    simpa using e.pc
  have live1 : Stable p s a1 := advance_stable (c := c) (n := 0) (r := .x12) (i.stream) live0 rfl
  have pc1 : a1.regs.get? .PC = some (sitePC c 1) :=
    advance_pc (c := c) (t := a0) (r := .x12) (n := 0) (m := 1) rfl
  have written1 : a1.regs.get? .x12 = some (i.stream) := advance_read (c := c) (n := 0) (t := a0) (r := .x12) (by decide)
  have live2 : Stable p s a2 := advance_stable (c := c) (n := 1) (r := .x11) (i.incoming.offset) live1 rfl
  have pc2 : a2.regs.get? .PC = some (sitePC c 2) :=
    advance_pc (c := c) (t := a1) (r := .x11) (n := 1) (m := 2) rfl
  have written2 : a2.regs.get? .x11 = some (i.incoming.offset) := advance_read (c := c) (n := 1) (t := a1) (r := .x11) (by decide)
  have live3 : Stable p s a3 := advance_stable (c := c) (n := 2) (r := .x12) (i.slot) live2 rfl
  have pc3 : a3.regs.get? .PC = some (sitePC c 3) :=
    advance_pc (c := c) (t := a2) (r := .x12) (n := 2) (m := 3) rfl
  have written3 : a3.regs.get? .x12 = some (i.slot) := advance_read (c := c) (n := 2) (t := a2) (r := .x12) (by decide)
  have live4 : Stable p s a4 := advance_stable (c := c) (n := 3) (r := .x15) (i.state + i.incoming.offset) live3 rfl
  have pc4 : a4.regs.get? .PC = some (sitePC c 4) :=
    advance_pc (c := c) (t := a3) (r := .x15) (n := 3) (m := 4) rfl
  have written4 : a4.regs.get? .x15 = some (i.state + i.incoming.offset) := advance_read (c := c) (n := 3) (t := a3) (r := .x15) (by decide)
  have live5 : Stable p s a5 := advance_stable (c := c) (n := 4) (r := .x13) (last i.queue) live4 rfl
  have pc5 : a5.regs.get? .PC = some (sitePC c 5) :=
    advance_pc (c := c) (t := a4) (r := .x13) (n := 4) (m := 5) rfl
  have written5 : a5.regs.get? .x13 = some (last i.queue) := advance_read (c := c) (n := 4) (t := a4) (r := .x13) (by decide)
  have live6 : Stable p s a6 := advance_stable (c := c) (n := 5) (r := .x16) (oldCount i) live5 rfl
  have pc6 : a6.regs.get? .PC = some (sitePC c 6) :=
    advance_pc (c := c) (t := a5) (r := .x16) (n := 5) (m := 6) rfl
  have written6 : a6.regs.get? .x16 = some (oldCount i) := advance_read (c := c) (n := 5) (t := a5) (r := .x16) (by decide)
  have live7 : Stable p s a7 := advance_stable (c := c) (n := 6) (r := .x15) (incomingLength i) live6 rfl
  have pc7 : a7.regs.get? .PC = some (sitePC c 7) :=
    advance_pc (c := c) (t := a6) (r := .x15) (n := 6) (m := 7) rfl
  have written7 : a7.regs.get? .x15 = some (incomingLength i) := advance_read (c := c) (n := 6) (t := a6) (r := .x15) (by decide)
  have live8 : Stable p s a8 := advance_stable (c := c) (n := 7) (r := .x14) (noneOffset) live7 rfl
  have pc8 : a8.regs.get? .PC = some (sitePC c 8) :=
    advance_pc (c := c) (t := a7) (r := .x14) (n := 7) (m := 8) rfl
  have written8 : a8.regs.get? .x14 = some (noneOffset) := advance_read (c := c) (n := 7) (t := a7) (r := .x14) (by decide)
  have x10at1 : a1.regs.get? .x10 = some (i.state) :=
    (advance_other (c := c) (t := a0) (n := 0) (r := .x12) (v := i.stream) (by decide) (by decide) (by decide)).trans e.state
  have x11at1 : a1.regs.get? .x11 = some (i.query) :=
    (advance_other (c := c) (t := a0) (n := 0) (r := .x12) (v := i.stream) (by decide) (by decide) (by decide)).trans e.query
  have x10at2 : a2.regs.get? .x10 = some (i.state) :=
    (advance_other (c := c) (t := a1) (n := 1) (r := .x11) (v := i.incoming.offset) (by decide) (by decide) (by decide)).trans x10at1
  have x12at2 : a2.regs.get? .x12 = some (i.stream) :=
    (advance_other (c := c) (t := a1) (n := 1) (r := .x11) (v := i.incoming.offset) (by decide) (by decide) (by decide)).trans written1
  have x10at3 : a3.regs.get? .x10 = some (i.state) :=
    (advance_other (c := c) (t := a2) (n := 2) (r := .x12) (v := i.slot) (by decide) (by decide) (by decide)).trans x10at2
  have x11at3 : a3.regs.get? .x11 = some (i.incoming.offset) :=
    (advance_other (c := c) (t := a2) (n := 2) (r := .x12) (v := i.slot) (by decide) (by decide) (by decide)).trans written2
  have x10at4 : a4.regs.get? .x10 = some (i.state) :=
    (advance_other (c := c) (t := a3) (n := 3) (r := .x15) (v := i.state + i.incoming.offset) (by decide) (by decide) (by decide)).trans x10at3
  have x11at4 : a4.regs.get? .x11 = some (i.incoming.offset) :=
    (advance_other (c := c) (t := a3) (n := 3) (r := .x15) (v := i.state + i.incoming.offset) (by decide) (by decide) (by decide)).trans x11at3
  have x12at4 : a4.regs.get? .x12 = some (i.slot) :=
    (advance_other (c := c) (t := a3) (n := 3) (r := .x15) (v := i.state + i.incoming.offset) (by decide) (by decide) (by decide)).trans written3
  have x10at5 : a5.regs.get? .x10 = some (i.state) :=
    (advance_other (c := c) (t := a4) (n := 4) (r := .x13) (v := last i.queue) (by decide) (by decide) (by decide)).trans x10at4
  have x11at5 : a5.regs.get? .x11 = some (i.incoming.offset) :=
    (advance_other (c := c) (t := a4) (n := 4) (r := .x13) (v := last i.queue) (by decide) (by decide) (by decide)).trans x11at4
  have x12at5 : a5.regs.get? .x12 = some (i.slot) :=
    (advance_other (c := c) (t := a4) (n := 4) (r := .x13) (v := last i.queue) (by decide) (by decide) (by decide)).trans x12at4
  have x15at5 : a5.regs.get? .x15 = some (i.state + i.incoming.offset) :=
    (advance_other (c := c) (t := a4) (n := 4) (r := .x13) (v := last i.queue) (by decide) (by decide) (by decide)).trans written4
  have x10at6 : a6.regs.get? .x10 = some (i.state) :=
    (advance_other (c := c) (t := a5) (n := 5) (r := .x16) (v := oldCount i) (by decide) (by decide) (by decide)).trans x10at5
  have x11at6 : a6.regs.get? .x11 = some (i.incoming.offset) :=
    (advance_other (c := c) (t := a5) (n := 5) (r := .x16) (v := oldCount i) (by decide) (by decide) (by decide)).trans x11at5
  have x12at6 : a6.regs.get? .x12 = some (i.slot) :=
    (advance_other (c := c) (t := a5) (n := 5) (r := .x16) (v := oldCount i) (by decide) (by decide) (by decide)).trans x12at5
  have x15at6 : a6.regs.get? .x15 = some (i.state + i.incoming.offset) :=
    (advance_other (c := c) (t := a5) (n := 5) (r := .x16) (v := oldCount i) (by decide) (by decide) (by decide)).trans x15at5
  have x13at6 : a6.regs.get? .x13 = some (last i.queue) :=
    (advance_other (c := c) (t := a5) (n := 5) (r := .x16) (v := oldCount i) (by decide) (by decide) (by decide)).trans written5
  have x10at7 : a7.regs.get? .x10 = some (i.state) :=
    (advance_other (c := c) (t := a6) (n := 6) (r := .x15) (v := incomingLength i) (by decide) (by decide) (by decide)).trans x10at6
  have x11at7 : a7.regs.get? .x11 = some (i.incoming.offset) :=
    (advance_other (c := c) (t := a6) (n := 6) (r := .x15) (v := incomingLength i) (by decide) (by decide) (by decide)).trans x11at6
  have x12at7 : a7.regs.get? .x12 = some (i.slot) :=
    (advance_other (c := c) (t := a6) (n := 6) (r := .x15) (v := incomingLength i) (by decide) (by decide) (by decide)).trans x12at6
  have x13at7 : a7.regs.get? .x13 = some (last i.queue) :=
    (advance_other (c := c) (t := a6) (n := 6) (r := .x15) (v := incomingLength i) (by decide) (by decide) (by decide)).trans x13at6
  have x16at7 : a7.regs.get? .x16 = some (oldCount i) :=
    (advance_other (c := c) (t := a6) (n := 6) (r := .x15) (v := incomingLength i) (by decide) (by decide) (by decide)).trans written6
  have x10at8 : a8.regs.get? .x10 = some (i.state) :=
    (advance_other (c := c) (t := a7) (n := 7) (r := .x14) (v := noneOffset) (by decide) (by decide) (by decide)).trans x10at7
  have x11at8 : a8.regs.get? .x11 = some (i.incoming.offset) :=
    (advance_other (c := c) (t := a7) (n := 7) (r := .x14) (v := noneOffset) (by decide) (by decide) (by decide)).trans x11at7
  have x12at8 : a8.regs.get? .x12 = some (i.slot) :=
    (advance_other (c := c) (t := a7) (n := 7) (r := .x14) (v := noneOffset) (by decide) (by decide) (by decide)).trans x12at7
  have x15at8 : a8.regs.get? .x15 = some (incomingLength i) :=
    (advance_other (c := c) (t := a7) (n := 7) (r := .x14) (v := noneOffset) (by decide) (by decide) (by decide)).trans written7
  have x13at8 : a8.regs.get? .x13 = some (last i.queue) :=
    (advance_other (c := c) (t := a7) (n := 7) (r := .x14) (v := noneOffset) (by decide) (by decide) (by decide)).trans x13at7
  have x16at8 : a8.regs.get? .x16 = some (oldCount i) :=
    (advance_other (c := c) (t := a7) (n := 7) (r := .x14) (v := noneOffset) (by decide) (by decide) (by decide)).trans x16at7

  have seen0 : observe c 0 a0 = expectedEvent c 0 := by
    simp [observe,expectedEvent,data, (show (0 : Fin 18).val = 0 from rfl), a0, e.query, i]
  have edge0 : ClosedSingle c p (expectedEvent c 0) a0 a1 := by
    exact oneLoad (t := a0) e live0 rfl 0 pc0 seen0 (i.query) (i.stream) (i.query)
      (by simp [reads,i]) (e.wellFormed.aligned.2.1) (e.wellFormed.query.1)
      (.Regidx 11) (.Regidx 12) 0 .x12 (i.stream) (by decide)
      (by change i.query + 0#64 = i.query; simp) (by intro m regs; apply readX11; rw [regs]; exact read_prepared (by decide) e.query) (fun _ => rfl) rfl

  have seen1 : observe c 1 a1 = expectedEvent c 1 := by
    simp [observe,expectedEvent,data, (show (1 : Fin 18).val = 1 from rfl), x11at1, i]
  have edge1 : ClosedSingle c p (expectedEvent c 1) a1 a2 := by
    exact oneLoad (t := a1) e live1 rfl 1 pc1 seen1 (address i.query 8) (i.incoming.offset) (i.query)
      (by simp [reads,i]) (alignedAt _ 8 e.wellFormed.aligned.2.1 (by decide)) (e.wellFormed.query.2)
      (.Regidx 11) (.Regidx 11) 8 .x11 (i.incoming.offset) (by decide)
      (by first | rfl | simp [address]) (by intro m regs; apply readX11; rw [regs]; exact read_prepared (by decide) x11at1) (fun _ => rfl) rfl

  have seen4 : observe c 4 a4 = expectedEvent c 4 := by
    simp [observe,expectedEvent,data, (show (4 : Fin 18).val = 4 from rfl), x12at4, i]
  have edge4 : ClosedSingle c p (expectedEvent c 4) a4 a5 := by
    exact oneLoad (t := a4) e live4 rfl 4 pc4 seen4 (address i.slot tailOffset) (last i.queue) (i.slot)
      (by simp [reads,i]) (alignedAt _ tailOffset slotAlign (by decide)) (e.wellFormed.tail)
      (.Regidx 12) (.Regidx 13) 96 .x13 (last i.queue) (by decide)
      (by first | rfl | simp [address]) (by intro m regs; apply readX12; rw [regs]; exact read_prepared (by decide) x12at4) (fun _ => rfl) rfl

  have seen5 : observe c 5 a5 = expectedEvent c 5 := by
    simp [observe,expectedEvent,data, (show (5 : Fin 18).val = 5 from rfl), x12at5, i]
  have edge5 : ClosedSingle c p (expectedEvent c 5) a5 a6 := by
    exact oneLoad (t := a5) e live5 rfl 5 pc5 seen5 (address i.slot bytesOffset) (oldCount i) (i.slot)
      (by simp [reads,i]) (alignedAt _ bytesOffset slotAlign (by decide)) (e.wellFormed.bytes)
      (.Regidx 12) (.Regidx 16) 104 .x16 (oldCount i) (by decide)
      (by first | rfl | simp [address]) (by intro m regs; apply readX12; rw [regs]; exact read_prepared (by decide) x12at5) (fun _ => rfl) rfl

  have seen6 : observe c 6 a6 = expectedEvent c 6 := by
    simp [observe,expectedEvent,data, (show (6 : Fin 18).val = 6 from rfl), x15at6, i]
  have edge6 : ClosedSingle c p (expectedEvent c 6) a6 a7 := by
    exact oneLoad (t := a6) e live6 rfl 6 pc6 seen6 (address (i.state + i.incoming.offset) lengthOffset) (incomingLength i) (i.state + i.incoming.offset)
      (by simp [reads,i]) (alignedAt _ lengthOffset chunkAlign (by decide)) ((e.wellFormed.lengths i.incoming (by simp [i])).1)
      (.Regidx 15) (.Regidx 15) 8 .x15 (incomingLength i) (by decide)
      (by first | rfl | simp [address]) (by intro m regs; apply readX15; rw [regs]; exact read_prepared (by decide) x15at6) (fun _ => rfl) rfl

  have edge2 : ClosedSingle c p (expectedEvent c 2) a2 a3 := by
    apply onePure e live2 e.image 2 pc2 rfl .x12 _ (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 10) (.Regidx 12) (.Regidx 12) .ADD).run m = _
    have output : (wX_bits (.Regidx 12) ((i.stream) + (i.state))).run m =
        .ok () (put m .x12 ((i.stream) + (i.state))) := rfl
    rw [BitVec.add_comm i.stream i.state] at output
    exact ShellSize.RISCV64.execute_add _ _ _ _ (i.stream) (i.state) _
      (by apply readX12; rw [regs]; exact read_prepared (by decide) x12at2) (by apply readX10; rw [regs]; exact read_prepared (by decide) x10at2)
      (by rw [BitVec.add_comm i.stream i.state]; exact output)

  have edge3 : ClosedSingle c p (expectedEvent c 3) a3 a4 := by
    apply onePure e live3 e.image 3 pc3 rfl .x15 _ (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 11) (.Regidx 10) (.Regidx 15) .ADD).run m = _
    have output : (wX_bits (.Regidx 15) ((i.state) + (i.incoming.offset))).run m =
        .ok () (put m .x15 ((i.state) + (i.incoming.offset))) := rfl
    exact ShellSize.RISCV64.execute_add _ _ _ _ (i.state) (i.incoming.offset) _
      (by apply readX10; rw [regs]; exact read_prepared (by decide) x10at3) (by apply readX11; rw [regs]; exact read_prepared (by decide) x11at3)
      output

  have edge7 : ClosedSingle c p (expectedEvent c 7) a7 a8 := by
    apply onePure e live7 e.image 7 pc7 rfl .x14 noneOffset (by decide)
    intro m _
    exact ShellSize.RISCV64.execute_addi _ _ (.Regidx 0) (.Regidx 14) (-1) 0 rfl rfl
  refine ⟨a8, ⟨?_,pc8,live8,rfl,x10at8,x11at8,x12at8,x13at8,written8,x15at8,x16at8⟩⟩
  apply PrefixPath.next edge0
  apply PrefixPath.next edge1
  apply PrefixPath.next edge2
  apply PrefixPath.next edge3
  apply PrefixPath.next edge4
  apply PrefixPath.next edge5
  apply PrefixPath.next edge6
  apply PrefixPath.next edge7
  exact .done _

end Libp2p.StreamAppend.RISCV64
