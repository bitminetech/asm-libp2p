import Proofs.GSSendPruneRISCV64Fill
import Proofs.GSSendPruneRISCV64Write
noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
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



theorem queueRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {a v : Word} (h : Writing c p s t 82 a v (bytes c p s)) :
    ∃ u, Segment c.base c.caller t (queuePhase c) u ∧ PublishArgs c p s u := by
  let m82 := t
  obtain ⟨l82,sp,arg,xreg,state,value,limit,mem⟩ := h
  have add82 := Observed.RISCV64.execute_addi (prepared c.base 82 m82) _
    (.Regidx 13) (.Regidx 10) (0) (c.state) (reg13 _ _ ((prepare_read (by decide)).trans state)) (put10 _ _)
  rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl,BitVec.add_zero] at add82
  let m83 := advanceRegister c.base 82 m82 .x10 (c.state)
  obtain ⟨h82,l83⟩ := l82.writeReg (j:=83) e .x10 (c.state) rfl (by decide) rfl add82
  have r82 : Recorded c (event c.base 82) m82 m83 := h82.recorded rfl
  have rd83 : loadWord p m83 (c.input+40) = word c.q.push.peer := by
    rw [sameRead p (show m83.mem = (bytes c p s).mem from mem)]; exact bytesPeer e z nz
  have p83 : m83.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m83,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m82,arg]
  have ok83 : c.readable (c.input+40) 8 := ⟨rfl,(.inr (.inl rfl))⟩
  let m84 := advanceRegister c.base 83 m83 .x13 (word c.q.push.peer)
  obtain ⟨h83,l84⟩ := l83.load (j:=84) (ptr:=c.input) (a:=c.input+40) (word:=word c.q.push.peer) e
    (.Regidx 11) (.Regidx 13) 40 .x13 id rfl ok83 (alignRead e ok83) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p83)) rd83 put13 rfl (by decide) rfl
  have r83 : Recorded c (event c.base 83 (some (c.input+40,8))) m83 m84 := by
    apply h83.recorded
    change event c.base 83 ((m83.regs.get? .x11).map (fun x => (x + (40#64),8))) = _
    rw [p83]; rfl
  have ptr84 : m84.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m84,m83,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m82,arg]
  have src84 : m84.regs.get? .x13 = some (word c.q.push.peer) := advance_known _ _ _ _ _ (by decide)
  have ok84 : c.writable (c.input+8) := w8 c
  let m85 := storeAdvanced p c.base 84 m84 (c.input+8) (word c.q.push.peer)
  obtain ⟨h84,l85⟩ := l84.store (j:=85) (word:=word c.q.push.peer) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 13) (.Regidx 11) 8 rfl ok84 (alignWrite e ok84) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr84))
    (reg13 _ _ ((prepare_read (by decide)).trans src84)) rfl
  have r84 : Recorded c (event c.base 84 (some (c.input+8,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [ptr84]; rfl
  obtain ⟨call,st⟩ := transferPublish e l85
  have r85 : Recorded c (event c.base 85) m85 (enterPublish c.base m85) := call.recorded rfl
  refine ⟨_,r82 ( r83 ( r84 ( r85 ( .done _)))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [fillEq]
    exact storeEq mem (c.input+8) (word c.q.push.peer) p
  · rw [enterPublish,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkPublish _)
  all_goals simp (disch := decide) only [enterPublish_other,m85,m84,m83,m82,advance_other,store_other,advance_known,sp,arg]

end Libp2p.GSSendPrune.RISCV64
