import Proofs.GSSendMsgRISCV64Fill
import Proofs.GSSendMsgRISCV64Write
noncomputable section
namespace Libp2p.GSSendMsg.RISCV64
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
    {a : Word} (h : Queued c p s t a (bytes c p s)) :
    ∃ u, Segment c.base c.caller t (queuePhase c) u ∧ PublishArgs c p s u := by
  let m75 := t
  obtain ⟨l75,sp,arg,xreg,state,mem⟩ := h
  have add75 := Observed.RISCV64.execute_addi (prepared c.base 75 m75) _
    (.Regidx 13) (.Regidx 10) (0) (c.state) (reg13 _ _ ((prepare_read (by decide)).trans state)) (put10 _ _)
  rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl,BitVec.add_zero] at add75
  let m76 := advanceRegister c.base 75 m75 .x10 (c.state)
  obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x10 (c.state) rfl (by decide) rfl add75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have rd76 : loadWord p m76 (c.input+40) = word c.q.push.peer := by
    rw [sameRead p (show m76.mem = (bytes c p s).mem from mem)]; exact bytesPeer e z nz
  have p76 : m76.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m76,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m75,arg]
  have ok76 : c.readable (c.input+40) 8 := ⟨rfl,(.inr (.inl rfl))⟩
  let m77 := advanceRegister c.base 76 m76 .x13 (word c.q.push.peer)
  obtain ⟨h76,l77⟩ := l76.load (j:=77) (ptr:=c.input) (a:=c.input+40) (word:=word c.q.push.peer) e
    (.Regidx 11) (.Regidx 13) 40 .x13 id rfl ok76 (alignRead e ok76) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p76)) rd76 put13 rfl (by decide) rfl
  have r76 : Recorded c (event c.base 76 (some (c.input+40,8))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x11).map (fun x => (x + (40#64),8))) = _
    rw [p76]; rfl
  have ptr77 : m77.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m77,m76,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m75,arg]
  have src77 : m77.regs.get? .x13 = some (word c.q.push.peer) := advance_known _ _ _ _ _ (by decide)
  have ok77 : c.writable (c.input+8) := w8 c
  let m78 := storeAdvanced p c.base 77 m77 (c.input+8) (word c.q.push.peer)
  obtain ⟨h77,l78⟩ := l77.store (j:=78) (word:=word c.q.push.peer) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 13) (.Regidx 11) 8 rfl ok77 (alignWrite e ok77) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr77))
    (reg13 _ _ ((prepare_read (by decide)).trans src77)) rfl
  have r77 : Recorded c (event c.base 77 (some (c.input+8,8))) m77 m78 := by
    apply h77.recorded
    change event c.base 77 ((m77.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [ptr77]; rfl
  obtain ⟨call,st⟩ := transferPublish e l78
  have r78 : Recorded c (event c.base 78) m78 (enterPublish c.base m78) := call.recorded rfl
  refine ⟨_,r75 ( r76 ( r77 ( r78 ( .done _)))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [fillEq]
    exact storeEq mem (c.input+8) (word c.q.push.peer) p
  · rw [enterPublish,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkPublish _)
  all_goals simp (disch := decide) only [enterPublish_other,m78,m77,m76,m75,advance_other,store_other,advance_known,sp,arg]

end Libp2p.GSSendMsg.RISCV64
