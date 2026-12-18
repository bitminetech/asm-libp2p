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


theorem stepMade (e : Boundary c p s) (value : loadWord p m (c.frame+48) = allocated c.q) (l62 : Live c p s t 62) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (madePath c) u ∧ Live c p s u (if allocated c.q = 0#64 then 65 else 64) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x14 = some (allocated c.q) := by
  let m62 := t
  have ptr62 : m62.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m62,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ok62 : c.readable (c.frame+48) 8 := ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  have read62 : loadWord p m62 (c.frame+48) = allocated c.q := by
    rw [sameRead p (show m62.mem = (m).mem from mem)]
    exact value
  let m63 := advanceRegister c.base 62 m62 .x14 (allocated c.q)
  obtain ⟨h62,l63⟩ := l62.load (j:=63) (ptr:=c.frame) (a:=c.frame+48) (word:=allocated c.q) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok62 (alignRead e ok62) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr62))
    read62 put14 rfl (by decide) rfl
  have r62 : Recorded c (event c.base 62 (some (c.frame+48,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr62]; rfl
  have bl : m63.regs.get? .x14 = some (allocated c.q) := by
    simp (disch := decide) only [m63,m62,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  let m64 := go c.base 63 65 m63 (allocated c.q = 0#64)
  obtain ⟨h63,l64⟩ := l63.choose (j:=65) (k:=64) e rfl (allocated c.q = 0#64) (branch63 e l63 bl)
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  refine ⟨m64,r62 (r63 (.done _)),l64,(go_mem _ 63 65 m63 (allocated c.q = 0#64)).trans mem,?_,?_⟩
  · simp (disch := decide) only [m64,m63,m62,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m64,m63,m62,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
