import Proofs.PeerEvictRISCV64Inspect

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem stateTwo (x : BitVec 32) : (x.setWidth 64 = 2#64) ↔ x = 2#32 := by bv_omega

theorem expiryRead {k : Nat} (e : Boundary c p s) (lt : k < c.q.count)
    (mem : t.mem = (spills c p s).mem) :
    mappedBytes (p.view t) (peer c.peers k+152) 8 = (c.q.entry k).expires := by
  have eq : p.view t = p.view (spills c p s) := by simp only [Placement.view,mem]
  rw [eq]
  refine (mapped_equal 8 ?_).trans (e.table k lt).2
  intro j hj
  apply spillsAway e (e.frameRecord k lt)
  change (c.record k).Contains (peer c.peers k + BitVec.ofNat 64 152 + BitVec.ofNat 64 j)
  rw [address_offset]
  exact region_contains_offset _ (e.recordValid k lt) _ (by change 152+j < 184; omega)

variable {k : Nat}

theorem skip (e : Boundary c p s) (h : Inspect c p s t k) (lt : k < c.q.count)
    (keep : ¬retained c.q k) :
    ∃ u, Segment c.base c.caller t [event c.base 12] u ∧
      Invariant c p s u k := by
  let t12 := t
  have l12 := h.live
  have cur : winner c.q k = winner c.q (k+1) := by
    rw [winner_step c.q lt]; simp [keep]
  have flag : ((c.q.entry k).state.setWidth 64 ≠ 2#64) := by
    simp [stateTwo]; exact keep
  let t13 := redirect c.base 12 7 t12
  have ex12 := branch12 e l12 h.state h.two
  simp only [if_pos flag] at ex12
  obtain ⟨h12,l13⟩ := l12.taken (j := 7) e ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  refine ⟨t13,edge12 (.done _),l13,h.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [t13]
  all_goals repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
  all_goals try rw [cur]
  · exact h.sp
  · exact h.shape
  · exact h.rows
  · exact h.peers
  · exact h.output
  · exact h.count
  · exact h.best
  · exact h.least
  · exact h.stride
  · exact h.two

theorem later (e : Boundary c p s) (h : Inspect c p s t k) (lt : k < c.q.count)
    (keep : retained c.q k) (gt : ¬(c.q.entry k).expires ≤ expiry c.q (winner c.q (k+1))) :
    ∃ u, Segment c.base c.caller t [event c.base 12,event c.base 13 (some (peer c.peers k+152,8)),event c.base 14] u ∧
      Invariant c p s u k := by
  let t12 := t
  have l12 := h.live
  have cur : winner c.q k = winner c.q (k+1) := by
    rw [winner_step c.q lt]; simp [keep,gt]
  have flag : ¬ ((c.q.entry k).state.setWidth 64 ≠ 2#64) := by
    simp [stateTwo]; exact keep
  let t13 := proceed c.base 12 t12
  have ex12 := branch12 e l12 h.state h.two
  simp only [if_neg flag] at ex12
  obtain ⟨h12,l13⟩ := l12.fall (j := 13) e rfl ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  have r13x6 : t13.regs.get? .x6 = some (peer c.peers k) := by
    simp only [t13]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.ptr
  let t14 := advanceRegister c.base 13 t13 .x7 (c.q.entry k).expires
  obtain ⟨h13,l14⟩ := l13.load (j := 14) (ptr := peer c.peers k) e (.Regidx 6) (.Regidx 7) 152 .x7 id
    rfl (.expires k lt) (aligned_offset _ 152 (e.recordAligned k lt) (by decide)) rfl
    (reg6 _ _ ((prepare_read (by decide)).trans r13x6)) (expiryRead e lt h.mem) put7 rfl (by decide) rfl
  have edge13 : Recorded c (event c.base 13 (some (peer c.peers k+152,8))) t13 t14 := by
    apply h13.recorded
    change event c.base 13 ((t13.regs.get? .x6).map (fun x => (x + 152#64,8))) = _
    rw [r13x6]; rfl
  have r14x7 : t14.regs.get? .x7 = some (c.q.entry k).expires := advance_known _ _ _ _ _ (by decide)
  have r14x16 : t14.regs.get? .x16 = some (expiry c.q (winner c.q (k+1))) := by
    simp only [t14,t13]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.least
  have ord := Nat.lt_of_not_le (mt BitVec.le_def.mpr gt)
  let t15 := redirect c.base 14 7 t14
  have ex14 := branch14 e l14 r14x16 r14x7
  simp only [if_pos ord] at ex14
  obtain ⟨h14,l15⟩ := l14.taken (j := 7) e ex14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  refine ⟨t15,edge12 (edge13 (edge14 (.done _))),l15,h.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [t15,t14,t13]
  all_goals repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
  all_goals try rw [cur]
  · exact h.sp
  · exact h.shape
  · exact h.rows
  · exact h.peers
  · exact h.output
  · exact h.count
  · exact h.best
  · exact h.least
  · exact h.stride
  · exact h.two

theorem choose (e : Boundary c p s) (h : Inspect c p s t k) (lt : k < c.q.count)
    (keep : retained c.q k) (le : (c.q.entry k).expires ≤ expiry c.q (winner c.q (k+1))) :
    ∃ u, Segment c.base c.caller t [event c.base 12,event c.base 13 (some (peer c.peers k+152,8)),event c.base 14,event c.base 15,event c.base 16,event c.base 17] u ∧
      Invariant c p s u k := by
  let t12 := t
  have l12 := h.live
  have cur : winner c.q k = some k := by
    rw [winner_step c.q lt]; simp [keep,le]
  have flag : ¬ ((c.q.entry k).state.setWidth 64 ≠ 2#64) := by
    simp [stateTwo]; exact keep
  let t13 := proceed c.base 12 t12
  have ex12 := branch12 e l12 h.state h.two
  simp only [if_neg flag] at ex12
  obtain ⟨h12,l13⟩ := l12.fall (j := 13) e rfl ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  have r13x6 : t13.regs.get? .x6 = some (peer c.peers k) := by
    simp only [t13]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.ptr
  let t14 := advanceRegister c.base 13 t13 .x7 (c.q.entry k).expires
  obtain ⟨h13,l14⟩ := l13.load (j := 14) (ptr := peer c.peers k) e (.Regidx 6) (.Regidx 7) 152 .x7 id
    rfl (.expires k lt) (aligned_offset _ 152 (e.recordAligned k lt) (by decide)) rfl
    (reg6 _ _ ((prepare_read (by decide)).trans r13x6)) (expiryRead e lt h.mem) put7 rfl (by decide) rfl
  have edge13 : Recorded c (event c.base 13 (some (peer c.peers k+152,8))) t13 t14 := by
    apply h13.recorded
    change event c.base 13 ((t13.regs.get? .x6).map (fun x => (x + 152#64,8))) = _
    rw [r13x6]; rfl
  have r14x7 : t14.regs.get? .x7 = some (c.q.entry k).expires := advance_known _ _ _ _ _ (by decide)
  have r14x16 : t14.regs.get? .x16 = some (expiry c.q (winner c.q (k+1))) := by
    simp only [t14,t13]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.least
  have ord := Nat.not_lt_of_ge (BitVec.le_def.mp le)
  let t15 := proceed c.base 14 t14
  have ex14 := branch14 e l14 r14x16 r14x7
  simp only [if_neg ord] at ex14
  obtain ⟨h14,l15⟩ := l14.fall (j := 15) e rfl ex14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  have r15x7 : t15.regs.get? .x7 = some ((c.q.entry k).expires) := by
    simp only [t15,t14,t13]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact r14x7
  let t16 := advanceRegister c.base 15 t15 .x16 ((c.q.entry k).expires + 0#64)
  obtain ⟨h15,l16⟩ := l15.writeReg (j := 16) e .x16 ((c.q.entry k).expires + 0#64) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_addi _ _ _ (.Regidx 16) (0) _
      (reg7 (prepared c.base 15 t15) _ ((prepare_read (by decide)).trans r15x7)) (put16 _ _))
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  have r16x14 : t16.regs.get? .x14 = some (BitVec.ofNat 64 k) := by
    simp only [t16,t15,t14,t13]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.count
  let t17 := advanceRegister c.base 16 t16 .x15 (BitVec.ofNat 64 k + 1#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j := 17) e .x15 (BitVec.ofNat 64 k + 1#64) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_addi _ _ _ (.Regidx 15) (1) _
      (reg14 (prepared c.base 16 t16) _ ((prepare_read (by decide)).trans r16x14)) (put15 _ _))
  have edge16 : Recorded c (event c.base 16) t16 t17 := h16.recorded rfl
  let t18 := redirect c.base 17 7 t17
  have ex17 := branch17 e l17
  obtain ⟨h17,l18⟩ := l17.taken (j := 7) e ex17
  have edge17 : Recorded c (event c.base 17) t17 t18 := h17.recorded rfl
  refine ⟨t18,edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (.done _)))))),l18,h.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [t18,t17,t16,t15,t14,t13]
  all_goals repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
  all_goals try rw [cur]
  · exact h.sp
  · exact h.shape
  · exact h.rows
  · exact h.peers
  · exact h.output
  · exact h.count
  · exact (advance_known _ _ _ _ _ (by decide)).trans (congrArg some (BitVec.ofNat_add ..).symm)
  · exact (advance_known _ _ _ _ _ (by decide)).trans (congrArg some (BitVec.add_zero _))
  · exact h.stride
  · exact h.two

theorem visitOne (e : Boundary c p s) (h : Invariant c p s t (k+1)) (lt : k < c.q.count) :
    ∃ u, Segment c.base c.caller t (visit c k) u ∧ Invariant c p s u k := by
  obtain ⟨v,pre,inv⟩ := inspect e h lt
  by_cases r : retained c.q k
  · by_cases le : (c.q.entry k).expires ≤ expiry c.q (winner c.q (k+1))
    · obtain ⟨u,post,done⟩ := choose e inv lt r le
      simp only [visit,r,le,if_true]
      exact ⟨_,pre.append post,done⟩
    obtain ⟨u,post,done⟩ := later e inv lt r le
    simp only [visit,r,le,if_true,if_false]
    exact ⟨_,pre.append post,done⟩
  obtain ⟨u,post,done⟩ := skip e inv lt r
  simp only [visit,r,if_false]
  exact ⟨_,pre.append post,done⟩

theorem loop (e : Boundary c p s) (n : Nat) (le : n ≤ c.q.count) (h : Invariant c p s t n) :
    ∃ u, Segment c.base c.caller t (scan c n) u ∧ Invariant c p s u 0 := by
  induction n generalizing t with
  | zero => exact ⟨_,.done _,h⟩
  | succ n ih =>
    obtain ⟨v,front,inv⟩ := visitOne e h le
    obtain ⟨u,last,done⟩ := ih (by omega) inv
    exact ⟨_,front.append last,done⟩

end Libp2p.PeerEvict.RISCV64
