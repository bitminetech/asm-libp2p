import Proofs.IdxDelRISCV64Probe
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem more (e : Boundary c p s) {i : Nat} {h : Word} (_hi : i < c.q.slots) (test : i+1 < c.q.slots)
    (inv : Frame c p s t 49 h (some (word i))) :
    ∃ u, Segment c.base c.caller t (advanceTrace c.base) u ∧
      Frame c p s u 41 h (some (word (i+1))) ∧ u.mem = t.mem := by
  have fr := inv
  have inc : word i + sign_extend (m:=64) (1 : BitVec 12) = word (i+1) := by
    rw [word,BitVec.ofNat_add]; rfl
  have test50 : (word (i+1)).toNat < (word c.q.slots).toNat := by
    have lim := e.valid.upper
    simp [word]
    omega
  let t0 := t
  have l0 := fr.live
  let m49 := prepared c.base 49 t0
  have ex49 := Observed.RISCV64.execute_addi m49 _ (.Regidx 17) (.Regidx 17) (1) _ (reg17 m49 _ ((prepare_read (by decide)).trans fr.cur)) (put17 m49 _)
  erw [inc] at ex49
  let t1 := advanceRegister c.base 49 t0 .x17 (word (i+1))
  obtain ⟨h49,l1⟩ := l0.writeReg (j:=50) e .x17 (word (i+1)) rfl (by decide) rfl ex49
  have edge49 : Recorded c (event c.base 49) t0 t1 := h49.recorded rfl
  have r17at1 : t1.regs.get? .x17 = some (word (i+1)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have ex50 := branch50 e l1 r17at1 r13at1
  dsimp only at ex50
  erw [if_pos test50] at ex50
  let t2 := redirect c.base 50 41 t1
  obtain ⟨h50,l2⟩ := l1.taken (j:=41) e ex50
  have edge50 : Recorded c (event c.base 50) t1 t2 := h50.recorded rfl
  have r10at2 : t2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at2 : t2.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at2 : t2.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r13at1
  have r14at2 : t2.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at2 : t2.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at2 : t2.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at2 : t2.regs.get? .x17 = some (word (i+1)) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r17at1
  exact ⟨t2,edge49 (edge50 (.done _)),⟨l2,r10at2,r12at2,r13at2,r14at2,r15at2,r16at2,r17at2⟩,rfl⟩

theorem wrap (e : Boundary c p s) {i : Nat} {h : Word} (hi : i < c.q.slots) (test : ¬ i+1 < c.q.slots)
    (inv : Frame c p s t 49 h (some (word i))) :
    ∃ u, Segment c.base c.caller t (advanceTrace c.base ++ wrapTrace c.base) u ∧
      Frame c p s u 41 h (some 0) ∧ u.mem = t.mem := by
  have fr := inv
  have inc : word i + sign_extend (m:=64) (1 : BitVec 12) = word (i+1) := by
    rw [word,BitVec.ofNat_add]; rfl
  have test50 : ¬ (word (i+1)).toNat < (word c.q.slots).toNat := by
    have lim := e.valid.upper
    simp [word]
    omega
  let t0 := t
  have l0 := fr.live
  let m49 := prepared c.base 49 t0
  have ex49 := Observed.RISCV64.execute_addi m49 _ (.Regidx 17) (.Regidx 17) (1) _ (reg17 m49 _ ((prepare_read (by decide)).trans fr.cur)) (put17 m49 _)
  erw [inc] at ex49
  let t1 := advanceRegister c.base 49 t0 .x17 (word (i+1))
  obtain ⟨h49,l1⟩ := l0.writeReg (j:=50) e .x17 (word (i+1)) rfl (by decide) rfl ex49
  have edge49 : Recorded c (event c.base 49) t0 t1 := h49.recorded rfl
  have r17at1 : t1.regs.get? .x17 = some (word (i+1)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have ex50 := branch50 e l1 r17at1 r13at1
  dsimp only at ex50
  erw [if_neg test50] at ex50
  let t2 := proceed c.base 50 t1
  obtain ⟨h50,l2⟩ := l1.fall (j:=51) e rfl ex50
  have edge50 : Recorded c (event c.base 50) t1 t2 := h50.recorded rfl
  let m51 := prepared c.base 51 t2
  have ex51 := Observed.RISCV64.execute_addi m51 _ (.Regidx 0) (.Regidx 17) (0) 0 rfl (put17 m51 _)
  let t3 := advanceRegister c.base 51 t2 .x17 (0#64)
  obtain ⟨h51,l3⟩ := l2.writeReg (j:=52) e .x17 (0#64) rfl (by decide) rfl ex51
  have edge51 : Recorded c (event c.base 51) t2 t3 := h51.recorded rfl
  let t4 := redirect c.base 52 41 t3
  obtain ⟨h52,l4⟩ := l3.taken (j:=41) e (jump52 e l3)
  have edge52 : Recorded c (event c.base 52) t3 t4 := h52.recorded rfl
  have r10at4 : t4.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at4 : t4.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at4 : t4.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact r13at1
  have r14at4 : t4.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at4 : t4.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at4 : t4.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at4 : t4.regs.get? .x17 = some (0#64) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  exact ⟨t4,edge49 (edge50 (edge51 (edge52 (.done _)))),⟨l4,r10at4,r12at4,r13at4,r14at4,r15at4,r16at4,r17at4⟩,rfl⟩

theorem advance (e : Boundary c p s) {i : Nat} {h : Word}
    (inv : Frame c p s t 49 h (some (word (pos c.q i)))) :
    ∃ u, Segment c.base c.caller t (nextTrace c.base c.key c.q i) u ∧
      Frame c p s u 41 h (some (word (pos c.q (i+1)))) ∧ u.mem = t.mem := by
  rw [nextTrace,pos_next e.valid]
  by_cases lt : pos c.q i+1 < c.q.slots
  · rw [if_pos lt,if_pos lt,List.append_nil]
    exact more e (pos_lt e.valid i) lt inv
  · rw [if_neg lt,if_neg lt]
    exact wrap e (pos_lt e.valid i) lt inv

end Libp2p.IdxDel.RISCV64
