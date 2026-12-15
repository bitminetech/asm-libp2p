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




theorem rehash (e : Boundary c p s) {x : Entry} {h j : Word} (ne : h ≠ word c.q.slots)
    (inv : Frame c p s t 45 h (some j) ∧ t.regs.get? .x5 = some (word (x.index+1))) :
    ∃ u, Segment c.base c.caller t (occupiedTrace c.base) u ∧
      HashStart c p s u h (some j) x ∧ u.mem = t.mem := by
  obtain ⟨fr,num⟩ := inv
  have down : word (x.index+1) + sign_extend (m:=64) (-1 : BitVec 12) = word x.index := by
    change word (x.index+1) + -1#64 = _
    rw [← BitVec.sub_eq_add_neg,word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have test46 : h ≠ word c.q.slots := ne
  let t0 := t
  have l0 := fr.live
  let m45 := prepared c.base 45 t0
  have ex45 := Observed.RISCV64.execute_addi m45 _ (.Regidx 5) (.Regidx 5) (-1) _ (reg5 m45 _ ((prepare_read (by decide)).trans num)) (put5 m45 _)
  erw [down] at ex45
  let t1 := advanceRegister c.base 45 t0 .x5 (word x.index)
  obtain ⟨h45,l1⟩ := l0.writeReg (j:=46) e .x5 (word x.index) rfl (by decide) rfl ex45
  have edge45 : Recorded c (event c.base 45) t0 t1 := h45.recorded rfl
  have r16at1 : t1.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have ex46 := branch46 e l1 r16at1 r13at1
  dsimp only at ex46
  erw [if_pos test46] at ex46
  let t2 := redirect c.base 46 5 t1
  obtain ⟨h46,l2⟩ := l1.taken (j:=5) e ex46
  have edge46 : Recorded c (event c.base 46) t1 t2 := h46.recorded rfl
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
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r16at1
  have r17at2 : t2.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r5at2 : t2.regs.get? .x5 = some (word x.index) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  exact ⟨t2,edge45 (edge46 (.done _)),⟨⟨l2,r10at2,r12at2,r13at2,r14at2,r15at2,r16at2,r17at2⟩,r5at2⟩,rfl⟩

theorem search (e : Boundary c p s) {x : Entry} {h j : Word} (ne : h = word c.q.slots)
    (inv : Frame c p s t 45 h (some j) ∧ t.regs.get? .x5 = some (word (x.index+1))) :
    ∃ u, Segment c.base c.caller t (occupiedTrace c.base) u ∧
      Frame c p s u 47 h (some j) ∧ u.regs.get? .x5 = some (word x.index) ∧ u.mem = t.mem := by
  obtain ⟨fr,num⟩ := inv
  have down : word (x.index+1) + sign_extend (m:=64) (-1 : BitVec 12) = word x.index := by
    change word (x.index+1) + -1#64 = _
    rw [← BitVec.sub_eq_add_neg,word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have test46 : ¬ h ≠ word c.q.slots := fun k => k ne
  let t0 := t
  have l0 := fr.live
  let m45 := prepared c.base 45 t0
  have ex45 := Observed.RISCV64.execute_addi m45 _ (.Regidx 5) (.Regidx 5) (-1) _ (reg5 m45 _ ((prepare_read (by decide)).trans num)) (put5 m45 _)
  erw [down] at ex45
  let t1 := advanceRegister c.base 45 t0 .x5 (word x.index)
  obtain ⟨h45,l1⟩ := l0.writeReg (j:=46) e .x5 (word x.index) rfl (by decide) rfl ex45
  have edge45 : Recorded c (event c.base 45) t0 t1 := h45.recorded rfl
  have r16at1 : t1.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have ex46 := branch46 e l1 r16at1 r13at1
  dsimp only at ex46
  erw [if_neg test46] at ex46
  let t2 := proceed c.base 46 t1
  obtain ⟨h46,l2⟩ := l1.fall (j:=47) e rfl ex46
  have edge46 : Recorded c (event c.base 46) t1 t2 := h46.recorded rfl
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
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r16at1
  have r17at2 : t2.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r5at2 : t2.regs.get? .x5 = some (word x.index) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  exact ⟨t2,edge45 (edge46 (.done _)),⟨l2,r10at2,r12at2,r13at2,r14at2,r15at2,r16at2,r17at2⟩,r5at2,rfl⟩

theorem hit (e : Boundary c p s) {x : Entry} {h j : Word} (_hx : x ∈ c.q.target :: c.q.entries)
    (test : x.index = c.q.target.index)
    (inv : Frame c p s t 47 h (some j) ∧ t.regs.get? .x5 = some (word x.index)) :
    ∃ u, Segment c.base c.caller t (matchTrace c.base) u ∧
      Frame c p s u 48 h (some j) ∧ u.mem = t.mem := by
  obtain ⟨fr,num⟩ := inv
  have test47 : ¬ word x.index ≠ word c.q.target.index := fun h => h (congrArg word test)
  let t0 := t
  have l0 := fr.live
  have ex47 := branch47 e l0 num fr.target
  dsimp only at ex47
  erw [if_neg test47] at ex47
  let t1 := proceed c.base 47 t0
  obtain ⟨h47,l1⟩ := l0.fall (j:=48) e rfl ex47
  have edge47 : Recorded c (event c.base 47) t0 t1 := h47.recorded rfl
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at1 : t1.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at1 : t1.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at1 : t1.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at1 : t1.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at1 : t1.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  exact ⟨t1,edge47 (.done _),⟨l1,r10at1,r12at1,r13at1,r14at1,r15at1,r16at1,r17at1⟩,rfl⟩

theorem miss (e : Boundary c p s) {x : Entry} {h j : Word} (hx : x ∈ c.q.target :: c.q.entries)
    (test : x.index ≠ c.q.target.index)
    (inv : Frame c p s t 47 h (some j) ∧ t.regs.get? .x5 = some (word x.index)) :
    ∃ u, Segment c.base c.caller t (matchTrace c.base) u ∧
      Frame c p s u 49 h (some j) ∧ u.mem = t.mem := by
  obtain ⟨fr,num⟩ := inv

  have limit := e.valid.upper
  have hi := (e.valid.bounds x hx).1
  have ht := (e.valid.bounds c.q.target (by simp)).1
  have test47 : word x.index ≠ word c.q.target.index := fun eq =>
    test ((word_eq (by omega) (by omega)).mp eq)
  let t0 := t
  have l0 := fr.live
  have ex47 := branch47 e l0 num fr.target
  dsimp only at ex47
  erw [if_pos test47] at ex47
  let t1 := redirect c.base 47 49 t0
  obtain ⟨h47,l1⟩ := l0.taken (j:=49) e ex47
  have edge47 : Recorded c (event c.base 47) t0 t1 := h47.recorded rfl
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at1 : t1.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at1 : t1.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at1 : t1.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at1 : t1.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at1 : t1.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  exact ⟨t1,edge47 (.done _),⟨l1,r10at1,r12at1,r13at1,r14at1,r15at1,r16at1,r17at1⟩,rfl⟩

theorem beginRepair (e : Boundary c p s) {h j : Word}
    (inv : Frame c p s t 48 h (some j)) :
    ∃ u, Segment c.base c.caller t (beginTrace c.base) u ∧
      Frame c p s u 49 j (some j) ∧ u.mem = t.mem := by
  have fr := inv
  let t0 := t
  have l0 := fr.live
  let m48 := prepared c.base 48 t0
  have ex48 := Observed.RISCV64.execute_addi m48 _ (.Regidx 17) (.Regidx 16) (0) _ (reg17 m48 _ ((prepare_read (by decide)).trans fr.cur)) (put16 m48 _)
  erw [show sign_extend (m:=64) (0 : BitVec 12) = 0#64 by rfl,BitVec.add_zero] at ex48
  let t1 := advanceRegister c.base 48 t0 .x16 (j)
  obtain ⟨h48,l1⟩ := l0.writeReg (j:=49) e .x16 (j) rfl (by decide) rfl ex48
  have edge48 : Recorded c (event c.base 48) t0 t1 := h48.recorded rfl
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at1 : t1.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at1 : t1.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at1 : t1.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at1 : t1.regs.get? .x16 = some (j) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r17at1 : t1.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  exact ⟨t1,edge48 (.done _),⟨l1,r10at1,r12at1,r13at1,r14at1,r15at1,r16at1,r17at1⟩,rfl⟩

theorem atHole (e : Boundary c p s) {h j : Word} (test65 : ¬ h = word c.q.slots)
    (inv : Frame c p s t 65 h (some j)) :
    ∃ u, Segment c.base c.caller t (endTrace c.base) u ∧
      Frame c p s u 66 h (some j) ∧ u.mem = t.mem := by
  have fr := inv
  let t0 := t
  have l0 := fr.live
  have ex65 := branch65 e l0 fr.hole fr.slots
  dsimp only at ex65
  erw [if_neg test65] at ex65
  let t1 := proceed c.base 65 t0
  obtain ⟨h65,l1⟩ := l0.fall (j:=66) e rfl ex65
  have edge65 : Recorded c (event c.base 65) t0 t1 := h65.recorded rfl
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at1 : t1.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at1 : t1.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at1 : t1.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at1 : t1.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at1 : t1.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  exact ⟨t1,edge65 (.done _),⟨l1,r10at1,r12at1,r13at1,r14at1,r15at1,r16at1,r17at1⟩,rfl⟩

theorem absent (e : Boundary c p s) {h j : Word} (test65 : h = word c.q.slots)
    (inv : Frame c p s t 65 h (some j)) :
    ∃ u, Segment c.base c.caller t (endTrace c.base) u ∧
      Frame c p s u 69 h (some j) ∧ u.mem = t.mem := by
  have fr := inv
  let t0 := t
  have l0 := fr.live
  have ex65 := branch65 e l0 fr.hole fr.slots
  dsimp only at ex65
  erw [if_pos test65] at ex65
  let t1 := redirect c.base 65 69 t0
  obtain ⟨h65,l1⟩ := l0.taken (j:=69) e ex65
  have edge65 : Recorded c (event c.base 65) t0 t1 := h65.recorded rfl
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at1 : t1.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at1 : t1.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at1 : t1.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at1 : t1.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at1 : t1.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at1 : t1.regs.get? .x17 = some (j) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  exact ⟨t1,edge65 (.done _),⟨l1,r10at1,r12at1,r13at1,r14at1,r15at1,r16at1,r17at1⟩,rfl⟩

end Libp2p.IdxDel.RISCV64
