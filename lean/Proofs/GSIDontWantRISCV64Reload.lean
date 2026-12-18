import Proofs.GSIDontWantRISCV64Spill
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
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


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}
theorem reload (e : Boundary c p s) (l42 : Live c p s t 42) (sp : t.regs.get? .x2 = some c.frame)
    (st : Delta p c.rest (spills c p s) t) (fx : Delta p c.edits (spilled c p cur n cell m) t) :
    ∃ u, Segment c.base c.caller t (restorePath c) u ∧ Live c p s u 47 ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some (word n) ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell := by
  let m42 := t
  have ptr42 : m42.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ok42 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  have read42 : loadWord p m42 (c.frame+16) = c.state := by
    exact keep16 e (st.same rfl)
  let m43 := advanceRegister c.base 42 m42 .x10 (c.state)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok42 (alignRead e ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr42))
    read42 put10 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+16,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr42]; rfl
  have ptr43 : m43.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ok43 : c.readable (c.frame+24) 8  := ⟨rfl,.inl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  have read43 : loadWord p m43 (c.frame+24) = c.request := by
    exact keep24 e (st.same rfl)
  let m44 := advanceRegister c.base 43 m43 .x11 (c.request)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok43 (alignRead e ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr43))
    read43 put11 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+24,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr43]; rfl
  have ptr44 : m44.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ok44 : c.readable (c.frame+32) 8  := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  have read44 : loadWord p m44 (c.frame+32) = word n := by
    exact spillRead32 e (fx.same rfl)
  let m45 := advanceRegister c.base 44 m44 .x12 (word n)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (ptr:=c.frame) (a:=c.frame+32) (word:=word n) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok44 (alignRead e ok44) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr44))
    read44 put12 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (c.frame+32,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr44]; rfl
  have ptr45 : m45.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ok45 : c.readable (c.frame+40) 8  := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))⟩
  have read45 : loadWord p m45 (c.frame+40) = cur := by
    exact spillRead40 e (fx.same rfl)
  let m46 := advanceRegister c.base 45 m45 .x13 (cur)
  obtain ⟨h45,l46⟩ := l45.load (j:=46) (ptr:=c.frame) (a:=c.frame+40) (word:=cur) e
    (.Regidx 2) (.Regidx 13) 40 .x13 id rfl ok45 (alignRead e ok45) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr45))
    read45 put13 rfl (by decide) rfl
  have r45 : Recorded c (event c.base 45 (some (c.frame+40,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr45]; rfl
  have ptr46 : m46.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ok46 : c.readable (c.frame+48) 8  := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))⟩
  have read46 : loadWord p m46 (c.frame+48) = cell := by
    exact spillRead48 e (fx.same rfl)
  let m47 := advanceRegister c.base 46 m46 .x14 (cell)
  obtain ⟨h46,l47⟩ := l46.load (j:=47) (ptr:=c.frame) (a:=c.frame+48) (word:=cell) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok46 (alignRead e ok46) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr46))
    read46 put14 rfl (by decide) rfl
  have r46 : Recorded c (event c.base 46 (some (c.frame+48,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr46]; rfl
  refine ⟨m47,r42 (r43 (r44 (r45 (r46 (.done _))))),l47,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m47,m46,m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
