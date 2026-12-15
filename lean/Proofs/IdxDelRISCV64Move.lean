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




theorem move (e : Boundary c p s) {i : Nat} {j : Word} {x : Entry} (hi : i < c.q.slots)
    (inv : Frame c p s t 59 (word i) (some j) ∧ t.regs.get? .x5 = some (word x.index)) :
    ∃ u, Segment c.base c.caller t (moveTrace c.base (cell c.state i)) u ∧
      Frame c p s u 49 j (some j) ∧
      u.mem = (storeCell p t (cell c.state i) (value x)).mem := by
  obtain ⟨fr,num⟩ := inv
  have inc : word x.index + sign_extend (m:=64) (1 : BitVec 12) = word (x.index+1) := by
    rw [word,BitVec.ofNat_add]; rfl
  have low : (word (x.index+1)).setWidth 32 = value x := by simp [word,value]
  let t0 := t
  have l0 := fr.live
  let m59 := prepared c.base 59 t0
  have ex59 := Observed.RISCV64.execute_addi m59 _ (.Regidx 5) (.Regidx 5) (1) _ (reg5 m59 _ ((prepare_read (by decide)).trans num)) (put5 m59 _)
  erw [inc] at ex59
  let t1 := advanceRegister c.base 59 t0 .x5 (word (x.index+1))
  obtain ⟨h59,l1⟩ := l0.writeReg (j:=60) e .x5 (word (x.index+1)) rfl (by decide) rfl ex59
  have edge59 : Recorded c (event c.base 59) t0 t1 := h59.recorded rfl
  let m60 := prepared c.base 60 t1
  have r16at1 : t1.regs.get? .x16 = some (word i) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have ex60 := IdxAdd.RISCV64.execute_slli m60 _ (.Regidx 16) (.Regidx 7) _ (reg16 m60 _ ((prepare_read (by decide)).trans r16at1)) (put7 m60 _)
  erw [cell_scale] at ex60
  let t2 := advanceRegister c.base 60 t1 .x7 (word (i*4))
  obtain ⟨h60,l2⟩ := l1.writeReg (j:=61) e .x7 (word (i*4)) rfl (by decide) rfl ex60
  have edge60 : Recorded c (event c.base 60) t1 t2 := h60.recorded rfl
  let m61 := prepared c.base 61 t2
  have r10at2 : t2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r7at2 : t2.regs.get? .x7 = some (word (i*4)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex61 := Observed.RISCV64.execute_add m61 _ (.Regidx 7) (.Regidx 10) (.Regidx 7) _ _ (reg10 m61 _ ((prepare_read (by decide)).trans r10at2)) (reg7 m61 _ ((prepare_read (by decide)).trans r7at2)) (put7 m61 _)
  let t3 := advanceRegister c.base 61 t2 .x7 (cell c.state i)
  obtain ⟨h61,l3⟩ := l2.writeReg (j:=62) e .x7 (cell c.state i) rfl (by decide) rfl ex61
  have edge61 : Recorded c (event c.base 61) t2 t3 := h61.recorded rfl
  have r7at3 : t3.regs.get? .x7 = some (cell c.state i) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r5at3 : t3.regs.get? .x5 = some (word (x.index+1)) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t4 := storeAdvanced p c.base 62 t3 (cell c.state i) ((word (x.index+1)).setWidth 32)
  obtain ⟨h62,l4⟩ := l3.store (j:=63) (a:=cell c.state i) (word:=word (x.index+1)) e
    (.Regidx 5) (.Regidx 7) rfl ⟨i,hi,rfl⟩ (cell_aligned e.layout hi)
    (reg7 _ _ ((prepare_read (by decide)).trans r7at3)) (reg5 _ _ ((prepare_read (by decide)).trans r5at3)) rfl
  have edge62 : Recorded c (event c.base 62 (some (cell c.state i,4))) t3 t4 := by
    apply h62.recorded
    change event c.base 62 ((t3.regs.get? .x7).map (fun x => (x + (0#64),4))) = _
    rw [r7at3]; simp only [Option.map_some,BitVec.add_zero]
  let m63 := prepared c.base 63 t4
  have r17at4 : t4.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have ex63 := Observed.RISCV64.execute_addi m63 _ (.Regidx 17) (.Regidx 16) (0) _ (reg17 m63 _ ((prepare_read (by decide)).trans r17at4)) (put16 m63 _)
  erw [show sign_extend (m:=64) (0 : BitVec 12) = 0#64 by rfl,BitVec.add_zero] at ex63
  let t5 := advanceRegister c.base 63 t4 .x16 (j)
  obtain ⟨h63,l5⟩ := l4.writeReg (j:=64) e .x16 (j) rfl (by decide) rfl ex63
  have edge63 : Recorded c (event c.base 63) t4 t5 := h63.recorded rfl
  let t6 := redirect c.base 64 49 t5
  obtain ⟨h64,l6⟩ := l5.taken (j:=49) e (jump64 e l5)
  have edge64 : Recorded c (event c.base 64) t5 t6 := h64.recorded rfl
  have r10at6 : t6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t6,t5,t4,t3,advance_other,proceeded,redirected,store_other]
    exact r10at2
  have r12at6 : t6.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at6 : t6.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at6 : t6.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at6 : t6.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at6 : t6.regs.get? .x16 = some (j) := by
    simp (disch := decide) only [t6,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r17at6 : t6.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t6,t5,advance_other,proceeded,redirected,store_other]
    exact r17at4
  exact ⟨t6,edge59 (edge60 (edge61 (edge62 (edge63 (edge64 (.done _)))))),⟨l6,r10at6,r12at6,r13at6,r14at6,r15at6,r16at6,r17at6⟩,by rw [← low]; rfl⟩

theorem clear (e : Boundary c p s) {i : Nat} {j : Word} (hi : i < c.q.slots)
    (inv : Frame c p s t 66 (word i) (some j)) :
    ∃ u, Segment c.base c.caller t (clearTrace c.base (cell c.state i)) u ∧
      Frame c p s u 69 (word i) (some j) ∧
      u.mem = (storeCell p t (cell c.state i) 0).mem := by
  have fr := inv
  let t0 := t
  have l0 := fr.live
  let m66 := prepared c.base 66 t0
  have ex66 := IdxAdd.RISCV64.execute_slli m66 _ (.Regidx 16) (.Regidx 7) _ (reg16 m66 _ ((prepare_read (by decide)).trans fr.hole)) (put7 m66 _)
  erw [cell_scale] at ex66
  let t1 := advanceRegister c.base 66 t0 .x7 (word (i*4))
  obtain ⟨h66,l1⟩ := l0.writeReg (j:=67) e .x7 (word (i*4)) rfl (by decide) rfl ex66
  have edge66 : Recorded c (event c.base 66) t0 t1 := h66.recorded rfl
  let m67 := prepared c.base 67 t1
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r7at1 : t1.regs.get? .x7 = some (word (i*4)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex67 := Observed.RISCV64.execute_add m67 _ (.Regidx 7) (.Regidx 10) (.Regidx 7) _ _ (reg10 m67 _ ((prepare_read (by decide)).trans r10at1)) (reg7 m67 _ ((prepare_read (by decide)).trans r7at1)) (put7 m67 _)
  let t2 := advanceRegister c.base 67 t1 .x7 (cell c.state i)
  obtain ⟨h67,l2⟩ := l1.writeReg (j:=68) e .x7 (cell c.state i) rfl (by decide) rfl ex67
  have edge67 : Recorded c (event c.base 67) t1 t2 := h67.recorded rfl
  have r7at2 : t2.regs.get? .x7 = some (cell c.state i) := by
    exact (advance_known _ _ _ _ _ (by decide))
  let t3 := storeAdvanced p c.base 68 t2 (cell c.state i) ((0#64).setWidth 32)
  obtain ⟨h68,l3⟩ := l2.store (j:=69) (a:=cell c.state i) (word:=0#64) e
    (.Regidx 0) (.Regidx 7) rfl ⟨i,hi,rfl⟩ (cell_aligned e.layout hi)
    (reg7 _ _ ((prepare_read (by decide)).trans r7at2)) rfl rfl
  have edge68 : Recorded c (event c.base 68 (some (cell c.state i,4))) t2 t3 := by
    apply h68.recorded
    change event c.base 68 ((t2.regs.get? .x7).map (fun x => (x + (0#64),4))) = _
    rw [r7at2]; simp only [Option.map_some,BitVec.add_zero]
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact r10at1
  have r12at3 : t3.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at3 : t3.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at3 : t3.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at3 : t3.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at3 : t3.regs.get? .x16 = some (word i) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at3 : t3.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  exact ⟨t3,edge66 (edge67 (edge68 (.done _))),⟨l3,r10at3,r12at3,r13at3,r14at3,r15at3,r16at3,r17at3⟩,rfl⟩

end Libp2p.IdxDel.RISCV64
