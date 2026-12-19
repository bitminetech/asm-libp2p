import Proofs.PeerDownRISCV64Choose
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem releaseJob (e : Boundary c p s) (l64 : Live c p s t 64)
    (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.a.state) (req : t.regs.get? .x11 = some c.a.request) (peer : t.regs.get? .x12 = some c.a.peer)
    (old : Original c.a (loadWord p t)) :
    ∃ u, Segment c.base c.caller t (releaseJobEvents c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some (releasePC c.base) ∧ u.regs.get? .x1 = some (c.base+284) ∧
      u.regs.get? .x2 = some c.frame ∧ controls u = controls t ∧
      u.regs.get? .x10 = some (c.work) ∧ u.regs.get? .x11 = some (c.a.child.cell) ∧ u.regs.get? .x12 = some (c.a.peer) ∧
      u.mem = (storeWord p t (c.frame) (word c.a.q.release.count)).mem := by
  have sep : c.a.request+24 ≠ c.frame := by
    intro eq
    apply (e.independent _ (.inl (e.inFrame c.frame (.inl rfl) 0 (by decide)))).2.1
    exact ⟨24,by decide,by rw [← eq];simp [address]⟩
  have off : loadWord p (storeWord p t c.frame (word c.a.q.release.count)) (c.a.request+24) =
      word c.a.q.departure.cellOffset := by
    rw [loadStore (t:=t) (x:=c.frame) (y:=c.a.request+24) e (.inl (.inl rfl))
        ⟨rfl,(.inr (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))⟩,writeView,if_neg sep]
    exact old.cell
  let m64 := t
  have p64_11 : m64.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m64,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]
  have ok64 : c.readable (c.a.request+16) 8 := ⟨rfl,(.inr (.inr (.inl (.inr (.inr (.inl rfl))))))⟩
  have value64 : loadWord p m64 (c.a.request+16) = word c.a.q.departure.rows.length := by
    exact old.count
  let m65 := advanceRegister c.base 64 m64 .x5 (word c.a.q.departure.rows.length)
  obtain ⟨h64,l65⟩ := l64.load (j:=65) (ptr:=c.a.request) (a:=c.a.request+16) (word:=word c.a.q.departure.rows.length) e
    (.Regidx 11) (.Regidx 5) 16 .x5 id rfl ok64 (e.aligned _ ok64) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p64_11)) value64 put5 rfl (by decide) rfl
  have r64 : Recorded c (event c.base 64 (some (c.a.request+16,8))) m64 m65 := by
    apply h64.recorded
    change event c.base 64 ((m64.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p64_11]; rfl
  have p65_5 : m65.regs.get? .x5 = some (word c.a.q.departure.rows.length) := by
    simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]
  have ex65 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 65 m65) _ (.Regidx 5) (.Regidx 5) .SLLI (word c.a.q.departure.rows.length) 3
    (reg5 _ _ ((prepare_read (by decide)).trans p65_5)) (put5 _ _)
  have count : BehaviourPenalty.RISCV64.shiftResult .SLLI (word c.a.q.departure.rows.length) 3 =
      word c.a.q.release.count := rowCount c.a
  rw [count] at ex65
  let m66 := advanceRegister c.base 65 m65 .x5 (word c.a.q.release.count)
  obtain ⟨h65,l66⟩ := l65.writeReg (j:=66) e .x5 (word c.a.q.release.count) rfl (by decide) rfl ex65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  have p66_2 : m66.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]
  have p66_5 : m66.regs.get? .x5 = some (word c.a.q.release.count) := by
    simp (disch := decide) only [m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]
  have ok66 : c.writable (c.frame) := (.inl (.inl rfl))
  let m67 := storeAdvanced p c.base 66 m66 (c.frame) (word c.a.q.release.count)
  obtain ⟨h66,l67⟩ := l66.store (j:=67) (ptr:=c.frame) (a:=c.frame) (word:=word c.a.q.release.count) e
    (.Regidx 5) (.Regidx 2) 0 rfl ok66 (alignWrite e ok66) (by change c.frame + 0#64 = _; simp)
    (read_x2 _ _ ((prepare_read (by decide)).trans p66_2)) (reg5 _ _ ((prepare_read (by decide)).trans p66_5)) rfl
  have r66 : Recorded c (event c.base 66 (some (c.frame,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p66_2]; simp
  have p67_11 : m67.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]
  have ok67 : c.readable (c.a.request+24) 8 := ⟨rfl,(.inr (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))⟩
  have value67 : loadWord p m67 (c.a.request+24) = word c.a.q.departure.cellOffset := by
    exact off
  let m68 := advanceRegister c.base 67 m67 .x5 (word c.a.q.departure.cellOffset)
  obtain ⟨h67,l68⟩ := l67.load (j:=68) (ptr:=c.a.request) (a:=c.a.request+24) (word:=word c.a.q.departure.cellOffset) e
    (.Regidx 11) (.Regidx 5) 24 .x5 id rfl ok67 (e.aligned _ ok67) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p67_11)) value67 put5 rfl (by decide) rfl
  have r67 : Recorded c (event c.base 67 (some (c.a.request+24,8))) m67 m68 := by
    apply h67.recorded
    change event c.base 67 ((m67.regs.get? .x11).map fun a => (a+24#64,8)) = _
    rw [p67_11]; rfl
  have p68_10 : m68.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m68,m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]
  have p68_5 : m68.regs.get? .x5 = some (word c.a.q.departure.cellOffset) := by
    simp (disch := decide) only [m68,m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]
  have ex68 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 68 m68) _ (.Regidx 10) (.Regidx 5) (.Regidx 11) .ADD (c.a.state) (word c.a.q.departure.cellOffset)
    (reg10 _ _ ((prepare_read (by decide)).trans p68_10)) (reg5 _ _ ((prepare_read (by decide)).trans p68_5)) (put11 _ _)
  let m69 := advanceRegister c.base 68 m68 .x11 (c.a.child.cell)
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x11 (c.a.child.cell) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have p69_2 : m69.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]
  have ex69 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 69 m69) _ (.Regidx 2) (.Regidx 10) .ADDI (c.frame) 0
    (read_x2 _ _ ((prepare_read (by decide)).trans p69_2)) (put10 _ _)
  have same69 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.frame) 0 = c.frame := by
    change c.frame + 0#64 = _
    simp
  rw [same69] at ex69
  let m70 := advanceRegister c.base 69 m69 .x10 (c.frame)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x10 (c.frame) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  obtain ⟨jump,stable⟩ := transferRelease e l70
  have r70 : Recorded c (event c.base 70) m70 (enterRelease c.base m70) := jump.recorded rfl
  refine ⟨_,(r64 (r65 (r66 (r67 (r68 (r69 (r70 (.done _)))))))),stable,read_put _ _ _,?_,?_,?_,?_, ?_, ?_, rfl⟩
  · rw [enterRelease,read_put_other _ _ _ _ (by decide),read_put,linkRelease]
  all_goals simp (disch := decide) only [Call.work,controls,enterRelease_other,m70,m69,m68,m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]

theorem releaseJobFrame (e : Boundary c p s) (slots : Slots c p t)
    (mem : u.mem = (storeWord p t (c.frame) (word c.a.q.release.count)).mem) :
    Delta p c.stackBytes t u ∧ Slots c p u ∧
    loadWord p u (c.frame) = word c.a.q.release.count := by
  have d0 := Delta.refl p c.stackBytes t
  have d1 := Delta.word e d0 (a:=c.frame) (.inl (.inl rfl))
    (fun i hi => Or.inl (e.inFrame _ (.inl rfl) i hi)) (word c.a.q.release.count)
  refine ⟨d1.same mem,⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩,?_ ⟩
  all_goals rw [sameRead p mem]
  · rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+88) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+48) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.state
  · rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+56) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.request
  · rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+64) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  · rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+72) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.peer
  · rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame) e (.inl (.inl rfl)) (canRead (.inl (.inl rfl))),writeView,if_pos rfl]

end Libp2p.PeerDown.RISCV64
