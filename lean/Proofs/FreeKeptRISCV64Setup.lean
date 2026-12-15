import Proofs.FreeKeptRISCV64Frame
import Proofs.FreeKeptRISCV64Branch

noncomputable section
namespace Libp2p.FreeKept.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem setup (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (entry c) t ∧ ReadyAt c p s t c.q.nodes ∧
      t.mem = (spills c p s).mem := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-32#12) input
  have adjust : c.stack + (-32#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let t1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have edge0 : Recorded c (event c.base 0) s t1 := first.recorded rfl
  have sp1 : t1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have val1 : t1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let t2 := storeAdvanced p c.base 1 t1 c.frame c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frame) (a := c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have edge1 : Recorded c (event c.base 1 (some (c.frame,8))) t1 t2 := by
    apply h1.recorded
    change event c.base 1 ((t1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have sp2 : t2.regs.get? .x2 = some c.frame :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp1


  have val2 : t2.regs.get? .x10 = some c.state :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.statePtr)
  let t3 := storeAdvanced p c.base 2 t2 (c.frame+8) c.state
  obtain ⟨h2,l3⟩ := l2.store (j := 3) (word := c.state) (ptr := c.frame) (a := c.frame+8) e
    (.Regidx 10) (.Regidx 2) 8 rfl (.inr (.inr (.inl rfl)))
    (aligned_offset _ 8 (frame_aligned e.stackAligned) (by decide)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.frame+8,8))) t2 t3 := by
    apply h2.recorded
    change event c.base 2 ((t2.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [sp2]; rfl
  obtain ⟨ah,f,lr,ptr⟩ := initial e
  have mm : t3.mem = (spills c p s).mem := rfl
  have rd := sameRead p mm
  refine ⟨t3,edge0 (edge1 (edge2 (.done _))),⟨l3,?_,?_,?_,?_,?_,?_⟩,mm⟩
  · exact (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans val2
  · exact (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp2
  · rw [rd]; exact ah
  · intro a ha; rw [mm]; exact f a ha
  · rw [rd]; exact lr
  rw [rd]; exact ptr

def readHead (c : Call) (t : Machine) (x : Address) := advanceRegister c.base 3 t .x5 x
def checkHead (c : Call) := [event c.base 3 (some (c.state+1984,8)),event c.base 4]

theorem test (e : Boundary c p s) {xs : List Node} (d : ReadyAt c p s t xs) :
    let m := readHead c t (head xs)
    Recorded c (event c.base 3 (some (c.state+1984,8))) t m ∧ Live c p s m 4 ∧
      m.regs.get? .x5 = some (head xs) := by
  let m := readHead c t (head xs)
  obtain ⟨h3,l4⟩ := d.live.load (j := 4) (ptr := c.state) (a := c.state+1984) (word := head xs) e
    (.Regidx 10) (.Regidx 5) 1984 .x5 id rfl ⟨rfl,stateWrite (keptSlot e.valid)⟩
    (aligned_offset _ 1984 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans d.state)) d.atHead.2.1 put5 rfl (by decide) rfl
  refine ⟨h3.recorded ?_,l4,advance_known _ _ _ _ _ (by decide)⟩
  change event c.base 3 ((t.regs.get? .x10).map (fun x => (x + 1984#64,8))) = _
  rw [d.state]; rfl

theorem empty (e : Boundary c p s) (d : ReadyAt c p s t []) :
    ∃ u, Segment c.base c.caller t (checkHead c) u ∧ Live c p s u 13 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = t.mem := by
  obtain ⟨r,l,x⟩ := test e d
  have a := branch4 e l x
  simp only [if_pos (by rfl : head [] = 0#64)] at a
  obtain ⟨br,n⟩ := l.taken (j:=13) e a
  refine ⟨_,r (br.recorded (data:=none) rfl (.done _)),n,?_,rfl⟩
  rw [redirected _ _ _ _ _ (by decide) (by decide),readHead,
    advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  exact d.stack

theorem nonempty (e : Boundary c p s) {h : Node} {xs : List Node} (d : ReadyAt c p s t (h::xs)) :
    ∃ u, Segment c.base c.caller t (checkHead c) u ∧ Live c p s u 5 ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x5 = some h.offset ∧ u.mem = t.mem := by
  obtain ⟨r,l,x⟩ := test e d
  have a := branch4 e l x
  have nz : head (h::xs) ≠ 0#64 := (d.atHead.1 h List.mem_cons_self).nonzero
  simp only [if_neg nz] at a
  obtain ⟨br,n⟩ := l.fall (j:=5) e rfl a
  refine ⟨_,r (br.recorded (data:=none) rfl (.done _)),n,?_,?_,?_,rfl⟩
  all_goals rw [proceeded _ _ _ _ (by decide) (by decide)]
  · rw [readHead,advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]; exact d.state
  · rw [readHead,advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]; exact d.stack
  exact x

end Libp2p.FreeKept.RISCV64
