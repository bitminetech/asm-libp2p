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


theorem stepSuccess (e : Boundary c p s) (val : loadWord p t (c.frame+48) = slot c.q) (l52 : Live c p s t 52) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (successPath c) u ∧ Live c p s u 106 ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x13 = some (slot c.q) := by
  let m52 := t
  have ptr52 : m52.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m52,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok52 : c.readable (c.frame+48) 8 := ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  have read52 : loadWord p m52 (c.frame+48) = slot c.q := by
    exact val
  let m53 := advanceRegister c.base 52 m52 .x13 (slot c.q)
  obtain ⟨h52,l53⟩ := l52.load (j:=53) (ptr:=c.frame) (a:=c.frame+48) (word:=slot c.q) e
    (.Regidx 2) (.Regidx 13) 48 .x13 id rfl ok52 (alignRead e ok52) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr52))
    read52 put13 rfl (by decide) rfl
  have r52 : Recorded c (event c.base 52 (some (c.frame+48,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr52]; rfl
  let m54 := redirect c.base 53 106 m53
  obtain ⟨h53,l54⟩ := jump53 e l53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  refine ⟨m54,r52 (r53 (.done _)),l54,mem,?_,?_⟩
  · simp (disch := decide) only [m54,m53,m52,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m54,m53,m52,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
