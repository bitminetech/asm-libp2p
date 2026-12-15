import Proofs.PeerEvictRISCV64Dispatch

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


open Sail.ConcurrencyInterfaceV1.PreSail
private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem execute_slli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (3 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 3 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (3 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (3 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem transfer (e : Boundary c p s) (l : Live c p s t 27) :
    Edge c 27 t (enterLeaf c.base t) ∧ Stable p s (enterLeaf c.base t) := by
  have prep : Stable p s (prepared c.base 27 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 27 t).regs.get? .PC = some (sitePC c.base 27) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 27 + (68#21).signExtend 64 = leaf c.base := by
    change c.base + 108#64 + 68#64 = c.base + 176#64
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 27 + (68#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    change Sail.BitVec.access (c.base + BitVec.ofNat 64 176) 0 = _
    exact VarintLength.RISCV64.aligned_offset _ e.even _ (by decide)
  have ex := execute_call (prepared c.base 27 t) (sitePC c.base 27) (sequentialTarget c.base 27)
    (68#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAddress (b : Address) : sequentialTarget b 27 = b+112 := by
  change b + 108#64 + 4#64 = b + 112#64
  rw [BitVec.add_assoc]; rfl

theorem enter_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterLeaf b s).regs.get? r = s.regs.get? r := by
  rw [enterLeaf,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


structure Staged (c : Call) (p : Mapping) (s t : Machine) (k : Nat) : Prop where
  stable : Stable p s t
  mem : t.mem = (marked c p s).mem
  pc : t.regs.get? .PC = some (leaf c.base)
  ra : t.regs.get? .x1 = some (c.base+112)
  sp : t.regs.get? .x2 = some c.frameBase
  shape : t.regs.get? .x10 = some c.shape
  row : t.regs.get? .x11 = some (topicRow c.rows c.q k)
  slot : t.regs.get? .x12 = some (peer c.peers k)

def send (c : Call) := [event c.base 19,event c.base 20,event c.base 21,event c.base 22,
    event c.base 23 (some (c.shape,8)),event c.base 24,event c.base 25,event c.base 26,event c.base 27]

theorem found {k : Nat} (e : Boundary c p s) (h : Published c p s t) (hit : selected c.q = some k) :
    ∃ u, Segment c.base c.caller t (send c) u ∧ Staged c p s u k := by
  let t19 := t
  have l19 := h.live
  have best : result c.q = BitVec.ofNat 64 (k+1) := by rw [result,hit]; rfl
  have r19x15 := h.best.trans (congrArg some best)
  have nz := nonzero e.valid (selected_bound hit)
  let t20 := proceed c.base 19 t19
  have ex19 := branch19 e l19 r19x15
  simp only [if_neg nz] at ex19
  obtain ⟨h19,l20⟩ := l19.fall (j := 20) e rfl ex19
  have edge19 : Recorded c (event c.base 19) t19 t20 := h19.recorded rfl
  have r20x15 : t20.regs.get? .x15 = some (BitVec.ofNat 64 (k+1)) := by
    simp only [t20]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact r19x15
  let t21 := advanceRegister c.base 20 t20 .x15 (BitVec.ofNat 64 (k+1) + (-1#64))
  obtain ⟨h20,l21⟩ := l20.writeReg (j := 21) e .x15 (BitVec.ofNat 64 (k+1) + (-1#64)) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_addi _ _ _ (.Regidx 15) (-1) _
      (reg15 (prepared c.base 20 t20) _ ((prepare_read (by decide)).trans r20x15)) (put15 _ _))
  have edge20 : Recorded c (event c.base 20) t20 t21 := h20.recorded rfl
  have dec : BitVec.ofNat 64 (k+1) + (-1#64) = BitVec.ofNat 64 k := by
    rw [← BitVec.sub_eq_add_neg]; exact decrease k
  have r21x15 : t21.regs.get? .x15 = some (BitVec.ofNat 64 k) :=
    (advance_known _ _ _ _ _ (by decide)).trans (congrArg some dec)
  have r21x17 : t21.regs.get? .x17 = some (184#64) := by
    simp only [t21,t20]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.stride
  let t22 := advanceRegister c.base 21 t21 .x6 (BitVec.ofNat 64 k * 184#64)
  obtain ⟨h21,l22⟩ := l21.writeReg (j := 22) e .x6 (BitVec.ofNat 64 k * 184#64) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_multiply _ _ _ (.Regidx 6) _ _ _
      (reg15 (prepared c.base 21 t21) _ ((prepare_read (by decide)).trans r21x15)) (reg17 (prepared c.base 21 t21) _ ((prepare_read (by decide)).trans r21x17)) (put6 _ _))
  have edge21 : Recorded c (event c.base 21) t21 t22 := h21.recorded rfl
  have r22x6 : t22.regs.get? .x6 = some (BitVec.ofNat 64 k * 184#64) :=
    advance_known _ _ _ _ _ (by decide)
  have r22x12 : t22.regs.get? .x12 = some (c.peers) := by
    simp only [t22,t21,t20]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.peers
  let t23 := advanceRegister c.base 22 t22 .x12 (c.peers + BitVec.ofNat 64 k * 184#64)
  obtain ⟨h22,l23⟩ := l22.writeReg (j := 23) e .x12 (c.peers + BitVec.ofNat 64 k * 184#64) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_add _ _ _ (.Regidx 12) _ _ _
      (reg12 (prepared c.base 22 t22) _ ((prepare_read (by decide)).trans r22x12)) (reg6 (prepared c.base 22 t22) _ ((prepare_read (by decide)).trans r22x6)) (put12 _ _))
  have edge22 : Recorded c (event c.base 22) t22 t23 := h22.recorded rfl
  have r23x10 : t23.regs.get? .x10 = some (c.shape) := by
    simp only [t23,t22,t21,t20]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.shape
  let t24 := advanceRegister c.base 23 t23 .x14 (BitVec.ofNat 64 c.q.row.count)
  obtain ⟨h23,l24⟩ := l23.load (j := 24) (ptr := c.shape) (a := c.shape) e (.Regidx 10) (.Regidx 14) 0 .x14 id
    rfl .shape e.shapeAligned (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans r23x10)) (readShape e h.mem) put14 rfl (by decide) rfl
  have edge23 : Recorded c (event c.base 23 (some (c.shape,8))) t23 t24 := by
    apply h23.recorded
    change event c.base 23 ((t23.regs.get? .x10).map (fun x => (x + 0#64,8))) = _
    rw [r23x10]; simp
  have r24x14 : t24.regs.get? .x14 = some (BitVec.ofNat 64 c.q.row.count) :=
    advance_known _ _ _ _ _ (by decide)
  have r24x15 : t24.regs.get? .x15 = some (BitVec.ofNat 64 k) := by
    simp only [t24,t23,t22,t21,t20]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact r21x15
  let t25 := advanceRegister c.base 24 t24 .x14 (BitVec.ofNat 64 c.q.row.count * BitVec.ofNat 64 k)
  obtain ⟨h24,l25⟩ := l24.writeReg (j := 25) e .x14 (BitVec.ofNat 64 c.q.row.count * BitVec.ofNat 64 k) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_multiply _ _ _ (.Regidx 14) _ _ _
      (reg14 (prepared c.base 24 t24) _ ((prepare_read (by decide)).trans r24x14)) (reg15 (prepared c.base 24 t24) _ ((prepare_read (by decide)).trans r24x15)) (put14 _ _))
  have edge24 : Recorded c (event c.base 24) t24 t25 := h24.recorded rfl
  have r25x14 : t25.regs.get? .x14 = some (BitVec.ofNat 64 c.q.row.count * BitVec.ofNat 64 k) :=
    advance_known _ _ _ _ _ (by decide)
  let t26 := advanceRegister c.base 25 t25 .x14 ((BitVec.ofNat 64 c.q.row.count * BitVec.ofNat 64 k) <<< (3 : Nat))
  obtain ⟨h25,l26⟩ := l25.writeReg (j := 26) e .x14 ((BitVec.ofNat 64 c.q.row.count * BitVec.ofNat 64 k) <<< (3 : Nat)) rfl (by decide) rfl
    (execute_slli _ _ _ (.Regidx 14) _ (reg14 (prepared c.base 25 t25) _ ((prepare_read (by decide)).trans r25x14)) (put14 _ _))
  have edge25 : Recorded c (event c.base 25) t25 t26 := h25.recorded rfl
  have r26x14 : t26.regs.get? .x14 =
      some ((BitVec.ofNat 64 c.q.row.count * BitVec.ofNat 64 k) <<< (3 : Nat)) :=
    advance_known _ _ _ _ _ (by decide)
  have r26x11 : t26.regs.get? .x11 = some (c.rows) := by
    simp only [t26,t25,t24,t23,t22,t21,t20]
    repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact h.rows
  let t27 := advanceRegister c.base 26 t26 .x11 (c.rows + ((BitVec.ofNat 64 c.q.row.count * BitVec.ofNat 64 k) <<< (3 : Nat)))
  obtain ⟨h26,l27⟩ := l26.writeReg (j := 27) e .x11 (c.rows + ((BitVec.ofNat 64 c.q.row.count * BitVec.ofNat 64 k) <<< (3 : Nat))) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_add _ _ _ (.Regidx 11) _ _ _
      (reg11 (prepared c.base 26 t26) _ ((prepare_read (by decide)).trans r26x11)) (reg14 (prepared c.base 26 t26) _ ((prepare_read (by decide)).trans r26x14)) (put11 _ _))
  have edge26 : Recorded c (event c.base 26) t26 t27 := h26.recorded rfl
  obtain ⟨h27,st⟩ := transfer e l27
  have edge27 : Recorded c (event c.base 27) t27 (enterLeaf c.base t27) := h27.recorded rfl
  refine ⟨_,edge19 (edge20 (edge21 (edge22 (edge23 (edge24 (edge25 (edge26 (edge27 (.done _))))))))),st,h.mem,read_put _ _ _,?_,?_,?_,?_,?_⟩
  · rw [enterLeaf,read_put_other _ _ _ _ (by decide),read_put,linkAddress]
  all_goals rw [enter_other _ _ _ (by decide) (by decide) (by decide)]
  all_goals simp only [t27,t26,t25,t24,t23,t22,t21,t20]
  all_goals repeat first | rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)] | rw [proceeded _ _ _ _ (by decide) (by decide)] | rw [redirected _ _ _ _ _ (by decide) (by decide)] | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
  · exact h.sp
  · exact h.shape
  · rw [row_equation]; exact advance_known _ _ _ _ _ (by decide)
  · rw [peer_equation]; exact advance_known _ _ _ _ _ (by decide)

end Libp2p.PeerEvict.RISCV64
