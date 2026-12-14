import Proofs.OnAppScoreRISCV64Branch

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

open ConnHandle.RISCV64 (read_x2 read_x5)
open VarintLength.RISCV64 (patchWord)

theorem read_frame {c : Call} {p : Mapping} {s t u : Machine} {i : Fin 17}
    (active : Active c p s t i) (regs : u.regs = (prepare c.base i t).regs) :
    (rX_bits (r 2)).run u = .ok c.frame u := by
  apply read_x2
  rw [regs,prepare_read (by decide)]
  exact active.stack

theorem Active.addNode {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 11)
    (node : t.regs.get? .x6 = some c.node) (offset : t.regs.get? .x5 = some (c.score p s)) :
    let u := advanceRegister c.base 11 t .x6 (c.node + c.score p s)
    ClosedStep c p s 11 t u ∧ Active c p s u 12 := by
  refine ⟨b.closeRegister a.stable a.loaded 11 a.pc .x6 _ rfl ?_,
    a.register .x6 _ rfl (by decide) rfl⟩
  intro m regs _ ready
  apply ready.write_register _ _ (by decide)
  exact ShellSize.RISCV64.execute_add _ (r 6) (r 5) (r 6) c.node (c.score p s) _
    (read_x6 _ _ (by rw [prepare_read (by decide),regs]; exact node))
    (read_x5 _ _ (by rw [prepare_read (by decide),regs]; exact offset)) (write_x6 _ _)

theorem update_path {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (hit : c.score p s ≠ 0#64)
    (a : Active c p s t 8) (offset : t.regs.get? .x5 = some (c.score p s))
    (node : mappedBytes (p.view t) c.frame 8 = c.node)
    (input : mappedBytes (p.view t) (c.frame + 8#64) 8 = c.input)
    (outside : Outside p s t [c.stack]) :
    ∃ u, Prefix c p s [8,9,10,11,12] t u ∧ Active c p s u 13 ∧
      u.mem = (patchWord t (p.physical (c.scoreAddress p s)) (c.bits p s)).mem := by
  let m9 := advanceRegister c.base 8 t .x6 c.node
  let m10 := advanceRegister c.base 9 m9 .x7 c.input
  let m11 := advanceRegister c.base 10 m10 .x7 (c.bits p s)
  let m12 := advanceRegister c.base 11 m11 .x6 (c.node + c.score p s)
  have atZero : c.frameWord c.frame := by simpa using frame_word c 0
  have atEight : c.frameWord (c.frame + 8#64) := frame_word c 1
  obtain ⟨e8,a9⟩ := a.load (j := 9) b (r 2) (r 6) .x6 id 0 c.frame c.frame c.node
    rfl (fun _ => read_frame a) (.inl atZero) (BitVec.add_zero _) (aligned_word b.stackAligned atZero)
    node write_x6 (by decide) (by decide) rfl
    (by simp only [observed,wrapperEvent,a.stack,Option.map_some]) rfl
  obtain ⟨e9,a10⟩ := a9.load (j := 10) b (r 2) (r 7) .x7 id 8 c.frame (c.frame + 8#64)
    c.input rfl (fun _ => read_frame a9) (.inl atEight) rfl (aligned_word b.stackAligned atEight)
    input write_x7 (by decide) (by decide) rfl
    (by simp only [observed,wrapperEvent,a9.stack,Option.map_some]) rfl
  have ptr : m10.regs.get? .x7 = some c.input := advance_known _ _ _ _ _ (by decide)
  have bits : mappedBytes (p.view m10) (c.input + 8#64) 8 = c.bits p s :=
    Boundary.keepWord outside b.stackPayload (byte_span _ b.payloadValid 8 8 (by change 8 + 8 ≤ 16; decide))
  obtain ⟨e10,a11⟩ := a10.load (j := 11) b (r 7) (r 7) .x7 id 8 c.input (c.input + 8#64)
    (c.bits p s) rfl (fun m regs => read_x7 m _ (by
      rw [regs,prepare_read (by decide)]; exact ptr)) (.inr (.inr (.inl rfl))) rfl
    (Peer.RISCV64.aligned_offset _ 8 b.inputAligned (by decide)) bits write_x7
    (by decide) (by decide) rfl (by
      change observed c.base 10 m10 = _
      simp only [observed,wrapperEvent,ptr,Option.map_some]) rfl
  have at6 : m11.regs.get? .x6 = some c.node := by
    rw [show m11 = advanceRegister c.base 10 m10 .x7 (c.bits p s) from rfl,
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      show m10 = advanceRegister c.base 9 m9 .x7 c.input from rfl,
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have at5 : m11.regs.get? .x5 = some (c.score p s) := by
    unfold m11 m10 m9
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact offset
  obtain ⟨e11,a12⟩ := a11.addNode b at6 at5
  have at7 : m12.regs.get? .x7 = some (c.bits p s) :=
    (advance_other _ 11 m11 .x6 .x7 _ (by decide) (by decide) (by decide)).trans
      (advance_known _ 10 m10 .x7 _ (by decide))
  have destination : m12.regs.get? .x6 = some (c.node + c.score p s) :=
    advance_known _ _ _ _ _ (by decide)
  obtain ⟨off,_,aligned,eq⟩ := hit_bounds b hit
  have align : (c.scoreAddress p s).toNat % 8 = 0 := by
    rw [eq]; exact Peer.RISCV64.aligned_offset _ off b.stateAligned aligned
  obtain ⟨e12,a13⟩ := a12.store (j := 13) b (r 7) (r 6) 120 (c.bits p s)
    (c.node + c.score p s) (c.scoreAddress p s) (.inr ⟨hit,rfl⟩) align rfl
    (fun m regs => read_x7 m _ (by rw [regs,prepare_read (by decide)]; exact at7))
    (fun m regs => read_x6 m _ (by rw [regs,prepare_read (by decide)]; exact destination))
    rfl (by
      change observed c.base 12 m12 = _
      simp only [observed,wrapperEvent,destination,Option.map_some,Call.scoreAddress]) rfl
  exact ⟨_, .cons e8 (.cons e9 (.cons e10 (.cons e11 (.cons e12 (.nil _))))),a13,rfl⟩

end Libp2p.OnAppScore.RISCV64
