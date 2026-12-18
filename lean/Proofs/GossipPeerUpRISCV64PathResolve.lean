import Proofs.GossipPeerUpRISCV64Ranges
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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


theorem stepResolve (e : Boundary c p s)  (l53 : Live c p s t 53) (mem : t.mem = (resolveMem c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (resolvePath c) u ∧ Stable p s u ∧ resolveArgs c p s u := by
  let m53 := t
  have ptr53 : m53.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok53 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read53 : loadWord p m53 (c.frame+16) = c.state := by
    exact keep16 e (t:=m53) (st.same rfl)
  let m54 := advanceRegister c.base 53 m53 .x10 (c.state)
  obtain ⟨h53,l54⟩ := l53.load (j:=54) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok53 (alignRead e ok53) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr53))
    read53 put10 rfl (by decide) rfl
  have r53 : Recorded c (event c.base 53 (some (c.frame+16,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr53]; rfl
  have src54 : m54.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ex54 := Observed.RISCV64.execute_addi (prepared c.base 54 m54) _ (.Regidx 2) (.Regidx 11) 88 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src54)) (put11 _ _)
  let m55 := advanceRegister c.base 54 m54 .x11 (c.frame+88)
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x11 (c.frame+88) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have src55 : m55.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ex55 := Observed.RISCV64.execute_addi (prepared c.base 55 m55) _ (.Regidx 2) (.Regidx 12) 96 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src55)) (put12 _ _)
  let m56 := advanceRegister c.base 55 m55 .x12 (c.frame+96)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x12 (c.frame+96) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  let m57 := enterResolve c.base m56
  obtain ⟨h56,stable⟩ := transferResolve e l56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  refine ⟨m57,r53 (r54 (r55 (r56 (.done _)))),stable,⟨?_,?_,?_,?_,?_⟩,?_,mem⟩
  · exact read_put _ _ _
  · unfold m57 enterResolve
    rw [read_put_other _ _ _ _ (by decide),read_put,linkResolve]
  · simp (disch := decide) only [m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.GossipPeerUp.RISCV64
