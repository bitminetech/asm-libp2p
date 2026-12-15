import Proofs.IdxFindRISCV64Ops
import Proofs.PeerEvictReference
import Proofs.PeerEvictRISCV64Ops

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def Recorded (c : Call) (o : Observation) (t u : Machine) : Prop :=
  ∀ {es v}, Segment c.base c.caller u es v → Segment c.base c.caller t (o::es) v

theorem Edge.recorded {i : Fin 32} {data : Option (Address × Nat)}
    (h : Edge c i t u) (obs : observe c.base (siteAt i) t = event c.base i data) :
    Recorded c (event c.base i data) t u := by
  rw [← obs]
  exact h


theorem Segment.append {b stop : Address} {xs ys : List Observation}
    (l : Segment b stop s xs t) (r : Segment b stop t ys u) : Segment b stop s (xs ++ ys) u := by
  induction l with
  | done => exact r
  | next i a b c d e f _ ih => exact .next i a b c d e f (ih r)

structure Invariant (c : Call) (p : Mapping) (s t : Machine) (n : Nat) : Prop where
  live : Live c p s t 7
  mem : t.mem = (spills c p s).mem
  sp : t.regs.get? .x2 = some c.frameBase
  shape : t.regs.get? .x10 = some c.shape
  rows : t.regs.get? .x11 = some c.rows
  peers : t.regs.get? .x12 = some c.peers
  output : t.regs.get? .x13 = some c.output
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 n)
  best : t.regs.get? .x15 = some (number (winner c.q n))
  least : t.regs.get? .x16 = some (expiry c.q (winner c.q n))
  stride : t.regs.get? .x17 = some 184#64
  two : t.regs.get? .x5 = some 2#64

theorem setup (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (initial c) t ∧ Invariant c p s t c.q.count := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-16#12) input
  have adjust : c.stack + (-16#12).signExtend 64 = c.frameBase := by
    rw [Call.frameBase,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let t1 := advanceRegister c.base 0 s .x2 c.frameBase
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frameBase rfl (by decide) rfl ex
  have edge0 : Recorded c (event c.base 0) s t1 := first.recorded rfl
  have sp1 : t1.regs.get? .x2 = some c.frameBase := advance_known _ _ _ _ _ (by decide)
  have val1 : t1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let t2 := storeAdvanced p c.base 1 t1 c.frameBase c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frameBase) (a := c.frameBase) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have edge1 : Recorded c (event c.base 1 (some (c.frameBase,8))) t1 t2 := by
    apply h1.recorded
    change event c.base 1 ((t1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have sp2 : t2.regs.get? .x2 = some c.frameBase :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp1

  have val2 : t2.regs.get? .x10 = some c.shape :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.shapePtr)
  have word : mappedBytes (p.view t2) (c.shape+8) 8 = BitVec.ofNat 64 c.q.count := by
    refine (mapped_equal 8 ?_).trans e.fields.2
    intro j hj
    apply spillsAway e e.frameInput
    change c.arg.Contains (c.shape+BitVec.ofNat 64 8+BitVec.ofNat 64 j)
    rw [address_offset]
    exact region_contains_offset _ e.argValid _ (by change 8+j < 16; omega)
  let t3 := advanceRegister c.base 2 t2 .x14 (BitVec.ofNat 64 c.q.count)
  obtain ⟨h2,l3⟩ := l2.load (j := 3) (ptr := c.shape) e (.Regidx 10) (.Regidx 14) 8 .x14 id
    rfl .count (aligned_offset _ 8 e.shapeAligned (by decide)) rfl
    (reg10 _ _ (by rw [prepare_read (by decide)]; exact val2)) word put14 rfl (by decide) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.shape+8,8))) t2 t3 := by
    apply h2.recorded
    change event c.base 2 ((t2.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [val2]; rfl
  let t4 := advanceRegister c.base 3 t3 .x15 (0#64)
  obtain ⟨h3,l4⟩ := l3.writeReg (j := 4) e .x15 (0#64) rfl (by decide) rfl
    (IdxFind.RISCV64.constant _ _ (.Regidx 15) (0#12) (put15 _ _))
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  let t5 := advanceRegister c.base 4 t4 .x16 (-1#64)
  obtain ⟨h4,l5⟩ := l4.writeReg (j := 5) e .x16 (-1#64) rfl (by decide) rfl
    (IdxFind.RISCV64.constant _ _ (.Regidx 16) (-1#12) (put16 _ _))
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  let t6 := advanceRegister c.base 5 t5 .x17 (184#64)
  obtain ⟨h5,l6⟩ := l5.writeReg (j := 6) e .x17 (184#64) rfl (by decide) rfl
    (IdxFind.RISCV64.constant _ _ (.Regidx 17) (184#12) (put17 _ _))
  have edge5 : Recorded c (event c.base 5) t5 t6 := h5.recorded rfl
  let t7 := advanceRegister c.base 6 t6 .x5 (2#64)
  obtain ⟨h6,l7⟩ := l6.writeReg (j := 7) e .x5 (2#64) rfl (by decide) rfl
    (IdxFind.RISCV64.constant _ _ (.Regidx 5) (2#12) (put5 _ _))
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  refine ⟨t7,edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (.done _))))))),l7,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (sp2)))))
  · exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (val2)))))
  · exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (e.rowsPtr)))))))
  · exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (e.peersPtr)))))))
  · exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (e.outputPtr)))))))
  · exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_known _ _ _ _ _ (by decide)))))
  · rw [winner_last]; exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  · rw [winner_last]; exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  · exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_known _ _ _ _ _ (by decide))
  · exact advance_known _ _ _ _ _ (by decide)

end Libp2p.PeerEvict.RISCV64
