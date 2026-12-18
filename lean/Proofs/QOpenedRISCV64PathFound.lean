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


theorem stepFound (e : Boundary c p s) (value : loadWord p m (c.frame+72) = inbound c.q) (l46 : Live c p s t 46) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (foundPath c) u ∧ Live c p s u (if inbound c.q = 0#64 then 65 else 48) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x14 = some (inbound c.q) := by
  let m46 := t
  have ptr46 : m46.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m46,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ok46 : c.readable (c.frame+72) 8 := ⟨rfl,.inl (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩
  have read46 : loadWord p m46 (c.frame+72) = inbound c.q := by
    rw [sameRead p (show m46.mem = (m).mem from mem)]
    exact value
  let m47 := advanceRegister c.base 46 m46 .x14 (inbound c.q)
  obtain ⟨h46,l47⟩ := l46.load (j:=47) (ptr:=c.frame) (a:=c.frame+72) (word:=inbound c.q) e
    (.Regidx 2) (.Regidx 14) 72 .x14 id rfl ok46 (alignRead e ok46) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr46))
    read46 put14 rfl (by decide) rfl
  have r46 : Recorded c (event c.base 46 (some (c.frame+72,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr46]; rfl
  have bl : m47.regs.get? .x14 = some (inbound c.q) := by
    simp (disch := decide) only [m47,m46,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  let m48 := go c.base 47 65 m47 (inbound c.q = 0#64)
  obtain ⟨h47,l48⟩ := l47.choose (j:=65) (k:=48) e rfl (inbound c.q = 0#64) (branch47 e l47 bl)
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  refine ⟨m48,r46 (r47 (.done _)),l48,(go_mem _ 47 65 m47 (inbound c.q = 0#64)).trans mem,?_,?_⟩
  · simp (disch := decide) only [m48,m47,m46,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m48,m47,m46,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
