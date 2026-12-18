import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64Ranges
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

variable {m n : Machine}


theorem stepUnused (e : Boundary c p s)  (l101 : Live c p s t 101) (mem : t.mem = (allocated c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (unusedPath c) u ∧ Stable p s u ∧ dropArgs c p s u := by
  let m101 := t
  have ptr101 : m101.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m101,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok101 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read101 : loadWord p m101 (c.frame+16) = c.state := by
    exact keep16 e st
  let m102 := advanceRegister c.base 101 m101 .x10 (c.state)
  obtain ⟨h101,l102⟩ := l101.load (j:=102) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok101 (alignRead e ok101) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr101))
    read101 put10 rfl (by decide) rfl
  have r101 : Recorded c (event c.base 101 (some (c.frame+16,8))) m101 m102 := by
    apply h101.recorded
    change event c.base 101 ((m101.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr101]; rfl
  have ptr102 : m102.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m102,m101,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok102 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  have read102 : loadWord p m102 (c.frame+24) = c.request := by
    exact keep24 e (st.same rfl)
  let m103 := advanceRegister c.base 102 m102 .x11 (c.request)
  obtain ⟨h102,l103⟩ := l102.load (j:=103) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok102 (alignRead e ok102) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr102))
    read102 put11 rfl (by decide) rfl
  have r102 : Recorded c (event c.base 102 (some (c.frame+24,8))) m102 m103 := by
    apply h102.recorded
    change event c.base 102 ((m102.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr102]; rfl
  have src103 : m103.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m103,m102,m101,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ex103 := Observed.RISCV64.execute_addi (prepared c.base 103 m103) _ (.Regidx 11) (.Regidx 11) 24 _
    (reg11 _ _ ((prepare_read (by decide)).trans src103)) (put11 _ _)
  let m104 := advanceRegister c.base 103 m103 .x11 (c.request+24)
  obtain ⟨h103,l104⟩ := l103.writeReg (j:=104) e .x11 (c.request+24) rfl (by decide) rfl ex103
  have r103 : Recorded c (event c.base 103) m103 m104 := h103.recorded rfl
  let m105 := enterDrop c.base m104
  obtain ⟨h104,stable⟩ := transferDrop e l104
  have r104 : Recorded c (event c.base 104) m104 m105 := h104.recorded rfl
  refine ⟨m105,r101 (r102 (r103 (r104 (.done _)))),stable,⟨?_,?_,?_,?_,?_⟩,mem⟩
  · exact read_put _ _ _
  · unfold m105 enterDrop
    rw [read_put_other _ _ _ _ (by decide),read_put,linkDrop]
  · simp (disch := decide) only [m105,m104,m103,m102,m101,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m105,m104,m103,m102,m101,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m105,m104,m103,m102,m101,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
