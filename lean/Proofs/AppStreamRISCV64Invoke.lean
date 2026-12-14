import Proofs.AppStreamRISCV64Setup

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x10 read_x11)
open MplexHeader.RISCV64 (Outside mapped_saved_word mapped_outside_word)
open ShellSize.RISCV64 (execute_addi)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers address_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false

theorem slotAddress (c : Call) (off : Nat) :
    c.slot off = c.frameAt (32 + off) := by
  unfold Call.slot Call.frameAt Call.frameBase
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have offset : c.stack - 32 = c.stack - 64 + 32#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [offset]

theorem slotWord (c : Call) (i : Fin 4) : c.frameWord (c.slot (i.val * 8)) := by
  refine ⟨⟨4 + i.val, by have := i.isLt; omega⟩, ?_⟩
  rw [slotAddress, Nat.add_mul]

theorem slotsApart {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) {i j : Fin 4} (apart : i ≠ j) :
    ∀ x < 8, ∀ y < 8, p.physical (c.slot (i.val * 8) + BitVec.ofNat 64 x) ≠
      p.physical (c.slot (j.val * 8)) + BitVec.ofNat 64 y := by
  intro x hx y hy eq
  have lx := b.frameSpan (slotWord c i) x hx
  have ly := b.frameSpan (slotWord c j) y hy
  rw [← b.contiguous _ (.inl (slotWord c j)) y hy] at eq
  apply (b.frameInjective _ _ lx ly ?_) eq
  intro same
  change c.frameBase + BitVec.ofNat 64 (i.val * 8) + BitVec.ofNat 64 x =
    c.frameBase + BitVec.ofNat 64 (j.val * 8) + BitVec.ofNat 64 y at same
  rw [address_offset, address_offset, BitVec.add_right_inj] at same
  have nat := congrArg BitVec.toNat same
  have left : i.val * 8 + x < 2^64 := by have := i.isLt; omega
  have right : j.val * 8 + y < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at nat
  exact apart (Fin.ext (by omega))

theorem savedSlot {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (i : Fin 4) (site : Fin 23) (word : Address) :
    mappedBytes (p.view (storeAdvanced p c.base site t (c.slot (i.val * 8)) word))
      (c.slot (i.val * 8)) 8 = word :=
  mapped_saved_word p t _ _ (b.contiguous _ (.inl (slotWord c i)))

theorem keptSlot {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) {i j : Fin 4} (different : i ≠ j) (site : Fin 23) (word : Address) :
    mappedBytes (p.view (storeAdvanced p c.base site t (c.slot (j.val * 8)) word))
      (c.slot (i.val * 8)) 8 = mappedBytes (p.view t) (c.slot (i.val * 8)) 8 :=
  mapped_outside_word p t _ _ _ (slotsApart b different)

theorem slotAligned (c : Call) (align : c.stack.toNat % 16 = 0) (i : Fin 4) :
    (c.slot (i.val * 8)).toNat % 8 = 0 := by
  exact aligned_offset _ _ (frame_aligned align) (by omega)

theorem saveWord {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 23}
    (b : Boundary c p s) (a : Active c p s t i) (k : Fin 4)
    (src : regidx) (imm : BitVec 12) (value : Address)
    (inst : (siteAt i).scalar = .STORE (imm, src, r 2, 8))
    (data : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok value m)
    (addr : c.frameBase + imm.signExtend 64 = c.slot (k.val * 8))
    (access : observed c.base i t = wrapperEvent c (c.live p s) i)
    (next : sequential 0 i = sitePC 0 j) :
    let u := storeAdvanced p c.base i t (c.slot (k.val * 8)) value
    ClosedStep c p (c.live p s) i t u ∧ Active c p s u j ∧ Outside p t u [c.wholeFrame, c.out] :=
  a.write b (k.val * 8) (slotWord c k) (slotAligned c b.stackAligned k) src imm value inst data addr access next

theorem read_x12 (s : Machine) (word : Address) (known : s.regs.get? .x12 = some word) :
    (rX_bits (r 12)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 word known]

theorem reserveOutput {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 4) :
    let u := advanceRegister c.base 4 t .x12 (c.slot 16)
    ClosedStep c p (c.live p s) 4 t u ∧ Active c p s u 5 := by
  refine ⟨b.closeRegister a.stable a.loaded 4 a.pc .x12 (c.slot 16) rfl ?_,
    a.register .x12 _ rfl (by decide) rfl⟩
  intro m regs mapping ready
  apply ready.write_register .x12 _ (by decide)
  have sp : (prepare c.base 4 m).regs.get? .x2 = some c.frameBase := by
    rw [prepare_read (by decide), regs]
    exact a.stack
  exact execute_addi _ _ (r 2) (r 12) 16 c.frameBase (read_x2 _ _ sp) rfl

theorem enterStream {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 5) :
    ClosedStep c p (c.live p s) 5 t (enterLeaf c.base t) ∧
      Stable p s (enterLeaf c.base t) ∧ Loaded c p (enterLeaf c.base t) := by
  refine ⟨⟨rfl, ?_⟩, (((a.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl,
    a.loaded.memory rfl⟩
  intro writes safe
  have ready := b.peerReady a.stable a.loaded 5 a.pc writes safe
  have preparedStable := ready.1.put .nextPC (sequential c.base 5) rfl
  have profile := b.profile _ preparedStable
  change fetchedStep c.base 5 (applyPeerWrites t writes)
    (applyPeerWrites (enterLeaf c.base t) writes)
  simp only [enterLeaf, ← put_peers, ← prepare_peers]
  exact call_leaf ready.2.2 profile.1 b.streamTarget

structure Invocation (c : Call) (p : Mapping) (s t : Machine) : Prop where
  path : Prefix c p (c.live p s) prefixPath s t
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (leaf c.base)
  stack : t.regs.get? .x2 = some c.frameBase
  node : t.regs.get? .x10 = some c.node
  input : t.regs.get? .x11 = some c.input
  output : t.regs.get? .x12 = some (c.slot 16)
  link : t.regs.get? .x1 = some (sequential c.base 5)
  savedNode : mappedBytes (p.view t) (c.slot 0) 8 = c.node
  savedOutput : mappedBytes (p.view t) (c.slot 8) 8 = c.output
  savedLink : mappedBytes (p.view t) (c.slot 24) 8 = c.caller
  outside : Outside p s t [c.wholeFrame, c.out]

theorem invocation {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) (loaded : Loaded c p s) :
    ∃ t, Invocation c p s t := by
  let a := advanceRegister c.base 0 s .x2 c.frameBase
  obtain ⟨edge0, active1⟩ := initial (slot := c.live p s) b loaded
  have keep0 (reg : Register) (ne0 : reg ≠ .PC) (ne1 : reg ≠ .nextPC) (ne2 : reg ≠ .x2) :
      a.regs.get? reg = s.regs.get? reg :=
    advance_other c.base 0 s .x2 reg c.frameBase ne0 ne1 ne2
  have link := (keep0 .x1 (by decide) (by decide) (by decide)).trans b.returnPtr
  let d := storeAdvanced p c.base 1 a (c.slot 24) c.caller
  have spA : a.regs.get? .x2 = some c.frameBase := active1.stack
  obtain ⟨edge1, active2, outside1⟩ := saveWord (t := a) (i := 1) (j := 2) b active1 3
    (r 1) 24 c.caller rfl
    (fun m eq => read_x1 m _ (by rw [eq, prepare_read (by decide)]; exact link))
    rfl (by simp only [observed, wrapperEvent, spA, Option.map_some]; rfl) rfl
  have dNode := (store_other p c.base 1 a (c.slot 24) c.caller .x10 (by decide) (by decide)).trans
    ((keep0 .x10 (by decide) (by decide) (by decide)).trans b.statePtr)
  let n := storeAdvanced p c.base 2 d (c.slot 0) c.node
  have spD : d.regs.get? .x2 = some c.frameBase := active2.stack
  obtain ⟨edge2, active3, outside2⟩ := saveWord (t := d) (i := 2) (j := 3) b active2 0
    (r 10) 0 c.node rfl
    (fun m eq => read_x10 m _ (by rw [eq, prepare_read (by decide)]; exact dNode))
    rfl (by simp only [observed, wrapperEvent, spD, Option.map_some,
      Call.slot, BitVec.add_zero]) rfl
  have nOut := (store_other p c.base 2 d (c.slot 0) c.node .x12 (by decide) (by decide)).trans
    ((store_other p c.base 1 a (c.slot 24) c.caller .x12 (by decide) (by decide)).trans
      ((keep0 .x12 (by decide) (by decide) (by decide)).trans b.outputPtr))
  let o := storeAdvanced p c.base 3 n (c.slot 8) c.output
  have spN : n.regs.get? .x2 = some c.frameBase := active3.stack
  obtain ⟨edge3, active4, outside3⟩ := saveWord (t := n) (i := 3) (j := 4) b active3 1
    (r 12) 8 c.output rfl
    (fun m eq => read_x12 m _ (by rw [eq, prepare_read (by decide)]; exact nOut))
    rfl (by simp only [observed, wrapperEvent, spN,
      Option.map_some]; rfl) rfl
  let q := advanceRegister c.base 4 o .x12 (c.slot 16)
  obtain ⟨edge4, active5⟩ := reserveOutput b active4
  obtain ⟨edge5, stable, image⟩ := enterStream b active5
  let u := enterLeaf c.base q
  have beforeCall (reg : Register) (noPC : reg ≠ .PC) (noNext : reg ≠ .nextPC)
      (noLink : reg ≠ .x1) : u.regs.get? reg = q.regs.get? reg := by
    unfold u enterLeaf
    rw [read_put_other _ _ _ _ noPC, read_put_other _ _ _ _ noLink, read_put_other _ _ _ _ noNext]
    exact prepare_read noNext
  have args (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC)
      (link : reg ≠ .x1) (out : reg ≠ .x12) (sp : reg ≠ .x2) :
      u.regs.get? reg = s.regs.get? reg :=
    (beforeCall reg pc next link).trans ((advance_other c.base 4 o .x12 reg _ pc next out).trans
      ((store_other p c.base 3 n (c.slot 8) c.output reg pc next).trans
        ((store_other p c.base 2 d (c.slot 0) c.node reg pc next).trans
         ((store_other p c.base 1 a (c.slot 24) c.caller reg pc next).trans (keep0 reg pc next sp)))))
  have spU := (beforeCall .x2 (by decide) (by decide) (by decide)).trans active5.stack
  have node := (args .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans b.statePtr
  have input := (args .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans b.inputPtr
  have out := (beforeCall .x12 (by decide) (by decide) (by decide)).trans
    (advance_known c.base 4 o .x12 _ (by decide))
  have pc := read_put (put (put (prepare c.base 5 q) .nextPC (leaf c.base)) .x1
    (sequential c.base 5)) .PC (leaf c.base)
  have lr : u.regs.get? .x1 = some (sequential c.base 5) := by
    unfold u enterLeaf
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  have outside : Outside p s u [c.wholeFrame, c.out] :=
    (Outside.same (s := s) (t := a) rfl).trans (outside1.trans
      (outside2.trans (outside3.trans (Outside.same rfl))))
  refine ⟨u, ⟨.cons edge0 (.cons edge1 (.cons edge2 (.cons edge3 (.cons edge4 (.cons edge5 (.nil _)))))),
    stable, image, pc, spU, node, input, out, lr, ?_, ?_, ?_, outside⟩⟩
  · change mappedBytes (p.view o) (c.slot 0) 8 = c.node
    exact (keptSlot (t := n) b (i := 0) (j := 1) (by decide) 3 c.output).trans
      (savedSlot (t := d) b 0 2 c.node)
  · exact savedSlot (t := n) b 1 3 c.output
  · change mappedBytes (p.view o) (c.slot 24) 8 = c.caller
    exact (keptSlot (t := n) b (i := 3) (j := 1) (by decide) 3 c.output).trans
      ((keptSlot (t := d) b (i := 3) (j := 0) (by decide) 2 c.node).trans
        (savedSlot (t := a) b 3 1 c.caller))

end Libp2p.AppStream.RISCV64
