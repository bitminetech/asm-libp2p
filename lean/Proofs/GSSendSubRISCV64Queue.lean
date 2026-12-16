import Proofs.GSSendSubRISCV64Options
import Proofs.GSSendSubRISCV64Fill
import Proofs.GSSendSubRISCV64Write
noncomputable section
namespace Libp2p.GSSendSub.RISCV64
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
    {a : Word} (h : AtOption c p s t 83 a (bytes c p s)) :
    ∃ u, Segment c.base c.caller t (queuePhase c) u ∧ PublishArgs c p s u := by
  let m83 := t
  obtain ⟨l83,sp,arg,xreg,state,mem⟩ := h
  have add83 := Observed.RISCV64.execute_addi (prepared c.base 83 m83) _
    (.Regidx 13) (.Regidx 10) (0) (c.state) (reg13 _ _ ((prepare_read (by decide)).trans state)) (put10 _ _)
  rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl,BitVec.add_zero] at add83
  let m84 := advanceRegister c.base 83 m83 .x10 (c.state)
  obtain ⟨h83,l84⟩ := l83.writeReg (j:=84) e .x10 (c.state) rfl (by decide) rfl add83
  have r83 : Recorded c (event c.base 83) m83 m84 := h83.recorded rfl
  have rd84 : loadWord p m84 (c.input+40) = word c.q.push.peer := by
    rw [sameRead p (show m84.mem = (bytes c p s).mem from mem)]; exact bytesPeer e z nz
  have p84 : m84.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m84,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m83,arg]
  have ok84 : c.readable (c.input+40) 8 := ⟨rfl,(.inr (.inl rfl))⟩
  let m85 := advanceRegister c.base 84 m84 .x13 (word c.q.push.peer)
  obtain ⟨h84,l85⟩ := l84.load (j:=85) (ptr:=c.input) (a:=c.input+40) (word:=word c.q.push.peer) e
    (.Regidx 11) (.Regidx 13) 40 .x13 id rfl ok84 (alignRead e ok84) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p84)) rd84 put13 rfl (by decide) rfl
  have r84 : Recorded c (event c.base 84 (some (c.input+40,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x11).map (fun x => (x + (40#64),8))) = _
    rw [p84]; rfl
  have ptr85 : m85.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m85,m84,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m83,arg]
  have src85 : m85.regs.get? .x13 = some (word c.q.push.peer) := advance_known _ _ _ _ _ (by decide)
  have ok85 : c.writable (c.input+8) := w8 c
  let m86 := storeAdvanced p c.base 85 m85 (c.input+8) (word c.q.push.peer)
  obtain ⟨h85,l86⟩ := l85.store (j:=86) (word:=word c.q.push.peer) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 13) (.Regidx 11) 8 rfl ok85 (alignWrite e ok85) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr85))
    (reg13 _ _ ((prepare_read (by decide)).trans src85)) rfl
  have r85 : Recorded c (event c.base 85 (some (c.input+8,8))) m85 m86 := by
    apply h85.recorded
    change event c.base 85 ((m85.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [ptr85]; rfl
  obtain ⟨call,st⟩ := transferPublish e l86
  have r86 : Recorded c (event c.base 86) m86 (enterPublish c.base m86) := call.recorded rfl
  refine ⟨_,r83 ( r84 ( r85 ( r86 ( .done _)))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [fillEq]
    exact storeEq mem (c.input+8) (word c.q.push.peer) p
  · rw [enterPublish,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkPublish _)
  all_goals simp (disch := decide) only [enterPublish_other,m86,m85,m84,m83,advance_other,store_other,advance_known,sp,arg]

end Libp2p.GSSendSub.RISCV64
