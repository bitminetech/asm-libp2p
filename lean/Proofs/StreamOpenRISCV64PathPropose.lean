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


theorem stepPropose (e : Boundary c p s)  (l48 : Live c p s t 48) (mem : t.mem = (offerMem c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (proposePath c) u ∧ Stable p s u ∧ offerArgs c p s u := by
  let m48 := t
  have ptr48 : m48.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok48 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read48 : loadWord p m48 (c.frame+16) = c.state := by
    exact keep16 e st
  let m49 := advanceRegister c.base 48 m48 .x10 (c.state)
  obtain ⟨h48,l49⟩ := l48.load (j:=49) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok48 (alignRead e ok48) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr48))
    read48 put10 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.frame+16,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr48]; rfl
  have src49 : m49.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 2) (.Regidx 11) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src49)) (put11 _ _)
  let m50 := advanceRegister c.base 49 m49 .x11 (c.frame+48)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x11 (c.frame+48) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  let m51 := enterOffer c.base m50
  obtain ⟨h50,stable⟩ := transferOffer e l50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  refine ⟨m51,r48 (r49 (r50 (.done _))),stable,⟨?_,?_,?_,?_,?_⟩,mem⟩
  · exact read_put _ _ _
  · unfold m51 enterOffer
    rw [read_put_other _ _ _ _ (by decide),read_put,linkOffer]
  · simp (disch := decide) only [m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
