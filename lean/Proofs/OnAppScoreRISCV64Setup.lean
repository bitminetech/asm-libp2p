import Proofs.OnAppScoreRISCV64Steps

noncomputable section
namespace Libp2p.OnAppScore.RISCV64

set_option linter.unusedSimpArgs false
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x10 read_x11)
open MplexHeader.RISCV64 (Outside mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (address_offset applyPeerWrites applyPeerWrites_regs put_peers)

variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

theorem Boundary.frameWrite {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) {address : Address} (inside : c.frameWord address) (site : Fin 17)
    (value : Address) : Outside p t (storeAdvanced p c.base site t address value) [c.stack] := by
  have old := VarintPut.RISCV64.Frame.refl p c.stack t
  have span := stack_span b.stackValid inside
  have patched := old.patchWord address value span (b.contiguous address (.inl inside))
    (fun j hj => (b.contiguous address (.inl inside) j hj).symm ▸ b.ordinary address (.inl inside) j hj)
  intro physical disjoint
  exact patched.outside physical (disjoint c.stack (by simp))

theorem Boundary.saved {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (i : Fin 4) (site : Fin 17) (word : Address) :
    mappedBytes (p.view (storeAdvanced p c.base site t
      (c.frame + BitVec.ofNat 64 (8 * i.val)) word)) (c.frame + BitVec.ofNat 64 (8 * i.val)) 8 = word :=
  mapped_saved_word p t _ word (b.contiguous _ (.inl (frame_word c i)))

theorem Boundary.otherFrame {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (i j : Fin 4) (apart : i ≠ j) (site : Fin 17) (word : Address) :
    mappedBytes (p.view (storeAdvanced p c.base site t
      (c.frame + BitVec.ofNat 64 (8 * j.val)) word)) (c.frame + BitVec.ofNat 64 (8 * i.val)) 8 =
    mappedBytes (p.view t) (c.frame + BitVec.ofNat 64 (8 * i.val)) 8 := by
  apply mapped_outside_word
  intro x hx y hy eq
  have lx := stack_span b.stackValid (frame_word c i) x hx
  have ly := stack_span b.stackValid (frame_word c j) y hy
  rw [← b.contiguous _ (.inl (frame_word c j)) y hy] at eq
  apply (b.stackInjective _ _ lx ly ?_) eq
  intro same
  rw [address_offset, address_offset, BitVec.add_right_inj] at same
  have nat := congrArg BitVec.toNat same
  have left : 8 * i.val + x < 2^64 := by have := i.isLt; omega
  have right : 8 * j.val + y < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at nat
  exact apart (Fin.ext (by omega))

def enterLeaf (base : Address) (s : Machine) : Machine :=
  put (put (put (prepare base 5 s) .nextPC (leaf base)) .x1 (sequential base 5)) .PC (leaf base)

theorem Active.call {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 5) :
    ClosedStep c p s 5 t (enterLeaf c.base t) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  have ready := b.peerReady a.stable a.loaded 5 a.pc writes safe
  have compressed := (b.profile _ (ready.1.put .nextPC (sequential c.base 5) rfl)).1
  have ran := call_leaf ready.2.2 compressed b.peerTarget
  simpa only [enterLeaf, prepare_peers, put_peers] using ran

omit peerPlacement in
theorem read_enterLeaf {base : Address} {t : Machine} {reg : Register}
    (noPC : reg ≠ .PC) (noLink : reg ≠ .x1) (noNext : reg ≠ .nextPC) :
    (enterLeaf base t).regs.get? reg = t.regs.get? reg := by
  rw [enterLeaf, read_put_other _ _ _ _ noPC, read_put_other _ _ _ _ noLink,
    read_put_other _ _ _ _ noNext, prepare_read noNext]

structure Prepared (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (leaf c.base)
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.resume
  node : t.regs.get? .x10 = some c.node
  input : t.regs.get? .x11 = some c.input
  output : t.regs.get? .x12 = some c.out
  savedLink : mappedBytes (p.view t) (c.frame + 24#64) 8 = c.caller
  savedNode : mappedBytes (p.view t) c.frame 8 = c.node
  savedInput : mappedBytes (p.view t) (c.frame + 8#64) 8 = c.input
  outside : Outside p s t [c.stack]

theorem setup {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) (image : Loaded c p s) :
    ∃ t, Prefix c p s [0,1,2,3,4,5] s t ∧ Prepared c p s t := by
  let t0 := advanceRegister c.base 0 s .x2 c.frame
  let t1 := storeAdvanced p c.base 1 t0 (c.frame + 24#64) c.caller
  let t2 := storeAdvanced p c.base 2 t1 (c.frame + 0#64) c.node
  let t3 := storeAdvanced p c.base 3 t2 (c.frame + 8#64) c.input
  let t4 := advanceRegister c.base 4 t3 .x12 c.out
  let t5 := enterLeaf c.base t4
  obtain ⟨e0,a1⟩ := initial b image
  change ClosedStep c p s 0 s t0 at e0
  change Active c p s t0 1 at a1
  have r0 (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (sp : reg ≠ .x2) :
      t0.regs.get? reg = s.regs.get? reg := advance_other _ _ _ _ _ _ pc next sp
  obtain ⟨e1,a2⟩ := a1.writeFrame (j := 2) b (r 1) 3 24 c.caller rfl
    (fun m h => read_x1 m _ (by rw [h,prepare_read (by decide),r0 _ (by decide) (by decide) (by decide)]; exact b.returnPtr))
    rfl (by simp only [observed, wrapperEvent, a1.stack, Option.map_some]) rfl
  change ClosedStep c p s 1 t0 t1 at e1
  change Active c p s t1 2 at a2
  have r1 (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (sp : reg ≠ .x2) :
      t1.regs.get? reg = s.regs.get? reg := (store_other _ _ _ _ _ _ _ pc next).trans (r0 reg pc next sp)
  obtain ⟨e2,a3⟩ := a2.writeFrame (j := 3) b (r 10) 0 0 c.node rfl
    (fun m h => read_x10 m _ (by rw [h,prepare_read (by decide),r1 _ (by decide) (by decide) (by decide)]; exact b.statePtr))
    rfl (by simp [observed,wrapperEvent,a2.stack]) rfl
  change ClosedStep c p s 2 t1 t2 at e2
  change Active c p s t2 3 at a3
  have r2 (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (sp : reg ≠ .x2) :
      t2.regs.get? reg = s.regs.get? reg := (store_other _ _ _ _ _ _ _ pc next).trans (r1 reg pc next sp)
  obtain ⟨e3,a4⟩ := a3.writeFrame (j := 4) b (r 11) 1 8 c.input rfl
    (fun m h => read_x11 m _ (by rw [h,prepare_read (by decide),r2 _ (by decide) (by decide) (by decide)]; exact b.inputPtr))
    rfl (by simp only [observed, wrapperEvent, a3.stack, Option.map_some]) rfl
  change ClosedStep c p s 3 t2 t3 at e3
  change Active c p s t3 4 at a4
  have r3 (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (sp : reg ≠ .x2) :
      t3.regs.get? reg = s.regs.get? reg := (store_other _ _ _ _ _ _ _ pc next).trans (r2 reg pc next sp)
  obtain ⟨e4,a5⟩ := a4.addi (j := 5) b (r 2) (r 12) .x12 id 16 c.frame rfl
    (fun m h => read_x2 m _ (by rw [h,prepare_read (by decide)]; exact a4.stack))
    write_x12 (by decide) (by decide) rfl rfl rfl
  change ClosedStep c p s 4 t3 t4 at e4
  change Active c p s t4 5 at a5
  have e5 := a5.call b
  change ClosedStep c p s 5 t4 t5 at e5
  refine ⟨t5,.cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.nil _)))))),?_⟩
  have stable : Stable p s t5 :=
    ((((a5.stable.put .nextPC (sequential c.base 5) rfl).put .nextPC (leaf c.base) rfl).put .x1 c.resume rfl).put .PC (leaf c.base) rfl)
  refine ⟨stable,a5.loaded.memory rfl,
    read_put _ _ _,(read_enterLeaf (t := t4) (base := c.base) (by decide) (by decide) (by decide)).trans a5.stack,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show t5 = enterLeaf c.base t4 from rfl, enterLeaf, read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · exact (read_enterLeaf (t := t4) (base := c.base) (by decide) (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((r3 _ (by decide) (by decide) (by decide)).trans b.statePtr))
  · exact (read_enterLeaf (t := t4) (base := c.base) (by decide) (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((r3 _ (by decide) (by decide) (by decide)).trans b.inputPtr))
  · exact (read_enterLeaf (t := t4) (base := c.base) (by decide) (by decide) (by decide)).trans (advance_known _ _ _ _ _ (by decide))
  · change mappedBytes (p.view t3) (c.frame + BitVec.ofNat 64 (8 * (3 : Fin 4).val)) 8 = _
    exact (b.otherFrame (t := t2) 3 1 (by decide) 3 c.input).trans
      ((b.otherFrame (t := t1) 3 0 (by decide) 2 c.node).trans (b.saved (t := t0) 3 1 c.caller))
  · have h := (b.otherFrame (t := t2) 0 1 (by decide) 3 c.input).trans
      (b.saved (t := t1) 0 2 c.node)
    change mappedBytes (p.view t3) c.frame 8 = c.node
    change mappedBytes (p.view t3) (c.frame + 0#64) 8 = c.node at h
    rwa [BitVec.add_zero] at h
  · exact b.saved (t := t2) 1 3 c.input
  · exact (Outside.same (s := s) (t := t0) rfl).trans
      ((b.frameWrite (t := t0) (frame_word c 3) 1 c.caller).trans
        ((b.frameWrite (t := t1) (frame_word c 0) 2 c.node).trans
          ((b.frameWrite (t := t2) (frame_word c 1) 3 c.input).trans (Outside.same (s := t3) (t := t5) rfl))))

end Libp2p.OnAppScore.RISCV64
