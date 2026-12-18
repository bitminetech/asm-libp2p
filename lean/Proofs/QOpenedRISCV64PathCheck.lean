import Proofs.QOpenedRISCV64Ranges
noncomputable section
namespace Libp2p.QOpened.RISCV64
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

variable {m n h : Machine}


theorem stepCheck (e : Boundary c p s) (value : loadWord p m (c.frame+48) = localSlot c.q) (l16 : Live c p s t 16) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (checkPath c) u ∧ Live c p s u (if localSlot c.q = 0#64 then 65 else 18) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x14 = some (localSlot c.q) := by
  let m16 := t
  have ptr16 : m16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ok16 : c.readable (c.frame+48) 8 := ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  have read16 : loadWord p m16 (c.frame+48) = localSlot c.q := by
    rw [sameRead p (show m16.mem = (m).mem from mem)]
    exact value
  let m17 := advanceRegister c.base 16 m16 .x14 (localSlot c.q)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+48) (word:=localSlot c.q) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put14 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+48,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr16]; rfl
  have bl : m17.regs.get? .x14 = some (localSlot c.q) := by
    simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  let m18 := go c.base 17 65 m17 (localSlot c.q = 0#64)
  obtain ⟨h17,l18⟩ := l17.choose (j:=65) (k:=18) e rfl (localSlot c.q = 0#64) (branch17 e l17 bl)
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  refine ⟨m18,r16 (r17 (.done _)),l18,(go_mem _ 17 65 m17 (localSlot c.q = 0#64)).trans mem,?_,?_⟩
  · simp (disch := decide) only [m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
