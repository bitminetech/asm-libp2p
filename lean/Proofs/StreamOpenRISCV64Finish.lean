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

theorem pop (e : Boundary c p s) (l47 : Live c p s t 109)
    (reg2at80 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t (c.frame+8) = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 109 (some (c.frame+8,8)),event c.base 110,event c.base 111]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t75 := advanceRegister c.base 109 t .x1 c.caller
  obtain ⟨h47,l48⟩ := l47.load (j := 110) (ptr := c.frame) (a := c.frame+8) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ⟨rfl,.inl (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))⟩ (alignWrite e (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))) rfl
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at80))
    link write_x1 rfl (by decide) rfl
  have edge47 : Recorded c (event c.base 109 (some (c.frame+8,8))) t t75 := by
    apply h47.recorded
    change event c.base 109 ((t.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [reg2at80]; rfl
  have reg2at81 : t75.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at80
  let t76 := advanceRegister c.base 110 t75 .x2 c.stack
  have effect48 := execute_stack_adjust (prepared c.base 110 t75) c.frame 208#12
    (by rw [prepare_read (by decide)]; exact reg2at81)
  have pop : c.frame + (208#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect48
  obtain ⟨h48,l49⟩ := l48.writeReg (j := 111) e .x2 c.stack rfl (by decide) rfl effect48
  have edge48 : Recorded c (event c.base 110) t75 t76 := h48.recorded rfl
  have reg1at82 : t76.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at82 : t76.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at82 : t76.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 111 t76) := l49.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 111 t76) c.caller (sequentialTarget c.base 111)
    (by rw [prepare_read (by decide)]; exact reg1at82) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge49 : Recorded c (event c.base 111) t76 (returns c.base c.caller t76) :=
    Edge.recorded (l49.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t76).regs.get? r = t76.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t76,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at82,
    (kept .x1 (by decide) (by decide)).trans reg1at82,
    (kept .x10 (by decide) (by decide)).trans reg10at82,rfl⟩
  · exact edge47 (edge48 (edge49 (.done _)))


theorem finish (e : Boundary c p s) (l106 : Live c p s t 106)
    (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.rest (spills c p s) t)
    (x : Word) (value : t.regs.get? .x13 = some x) :
    ∃ u, Segment c.base c.caller t (finishPath c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = (storeWord p t c.actions x).mem ∧ Delta p c.owned s u := by
  let m106 := t
  have ptr106 : m106.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m106,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,sp,value,BitVec.add_zero] <;> rfl
  have ok106 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  have read106 : loadWord p m106 (c.frame+32) = c.actions := by
    exact keep32 e d
  let m107 := advanceRegister c.base 106 m106 .x12 (c.actions)
  obtain ⟨h106,l107⟩ := l106.load (j:=107) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok106 (alignRead e ok106) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr106))
    read106 put12 rfl (by decide) rfl
  have r106 : Recorded c (event c.base 106 (some (c.frame+32,8))) m106 m107 := by
    apply h106.recorded
    change event c.base 106 ((m106.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr106]; rfl
  have ptr107 : m107.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m107,m106,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,sp,value,BitVec.add_zero] <;> rfl
  have val107 : m107.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m107,m106,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,sp,value,BitVec.add_zero] <;> rfl
  let m108 := storeAdvanced p c.base 107 m107 (c.actions) (x)
  have ok107 : c.writable (c.actions) := (.inr (.inl rfl) : c.writable c.actions)
  obtain ⟨h107,l108⟩ := l107.store (j:=108) (word:=x) (ptr:=c.actions) (a:=c.actions) e
    (.Regidx 13) (.Regidx 12) 0 rfl ok107 (alignWrite e ok107) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr107))
    (reg13 _ _ ((prepare_read (by decide)).trans val107)) rfl
  have r107 : Recorded c (event c.base 107 (some (c.actions,8))) m107 m108 := by
    apply h107.recorded
    change event c.base 107 ((m107.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr107]; simp
  have ex108 := Observed.RISCV64.execute_addi (prepared c.base 108 m108) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 108 m108) = .ok 0#64 _ from rfl) (put10 _ _)
  let m109 := advanceRegister c.base 108 m108 .x10 (0#64)
  obtain ⟨h108,l109⟩ := l108.writeReg (j:=109) e .x10 (0#64) rfl (by decide) rfl ex108
  have r108 : Recorded c (event c.base 108) m108 m109 := h108.recorded rfl

  have st : Delta p c.rest (spills c p s) m109 := by
    apply Delta.set e d (a:=c.actions) ok107 _ x
    intro a g
    obtain ⟨⟨j,hj⟩,rfl⟩ := g
    exact .inr (.inr (.inl (region_contains_offset _ e.actionValid _ hj)))
  have reg : m109.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m109,m108,m107,m106,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,sp,value,BitVec.add_zero] <;> rfl
  obtain ⟨w,tail,h,pc,stack,lr,code,mem⟩ := pop e l109 reg (advance_known _ _ _ _ _ (by decide)) (keep8 e st)
  exact ⟨w,r106 (r107 (r108 tail)),h,pc,stack,lr,code,mem,(ownedChange e st).same mem⟩

end Libp2p.StreamOpen.RISCV64
