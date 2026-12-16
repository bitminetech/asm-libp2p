import Proofs.GSSendGraftRISCV64Fill
import Proofs.GSSendGraftRISCV64Write
noncomputable section
namespace Libp2p.GSSendGraft.RISCV64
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
  let m64 := t
  obtain ⟨l64,sp,arg,xreg,state,mem⟩ := h
  have add64 := Observed.RISCV64.execute_addi (prepared c.base 64 m64) _
    (.Regidx 13) (.Regidx 10) (0) (c.state) (reg13 _ _ ((prepare_read (by decide)).trans state)) (put10 _ _)
  rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl,BitVec.add_zero] at add64
  let m65 := advanceRegister c.base 64 m64 .x10 (c.state)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x10 (c.state) rfl (by decide) rfl add64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have rd65 : loadWord p m65 (c.input+40) = word c.q.push.peer := by
    rw [sameRead p (show m65.mem = (bytes c p s).mem from mem)]; exact bytesPeer e z nz
  have p65 : m65.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m65,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m64,arg]
  have ok65 : c.readable (c.input+40) 8 := ⟨rfl,(.inr (.inl rfl))⟩
  let m66 := advanceRegister c.base 65 m65 .x13 (word c.q.push.peer)
  obtain ⟨h65,l66⟩ := l65.load (j:=66) (ptr:=c.input) (a:=c.input+40) (word:=word c.q.push.peer) e
    (.Regidx 11) (.Regidx 13) 40 .x13 id rfl ok65 (alignRead e ok65) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p65)) rd65 put13 rfl (by decide) rfl
  have r65 : Recorded c (event c.base 65 (some (c.input+40,8))) m65 m66 := by
    apply h65.recorded
    change event c.base 65 ((m65.regs.get? .x11).map (fun x => (x + (40#64),8))) = _
    rw [p65]; rfl
  have ptr66 : m66.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m66,m65,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m64,arg]
  have src66 : m66.regs.get? .x13 = some (word c.q.push.peer) := advance_known _ _ _ _ _ (by decide)
  have ok66 : c.writable (c.input+8) := w8 c
  let m67 := storeAdvanced p c.base 66 m66 (c.input+8) (word c.q.push.peer)
  obtain ⟨h66,l67⟩ := l66.store (j:=67) (word:=word c.q.push.peer) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 13) (.Regidx 11) 8 rfl ok66 (alignWrite e ok66) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr66))
    (reg13 _ _ ((prepare_read (by decide)).trans src66)) rfl
  have r66 : Recorded c (event c.base 66 (some (c.input+8,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [ptr66]; rfl
  obtain ⟨call,st⟩ := transferPublish e l67
  have r67 : Recorded c (event c.base 67) m67 (enterPublish c.base m67) := call.recorded rfl
  refine ⟨_,r64 ( r65 ( r66 ( r67 ( .done _)))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [fillEq]
    exact storeEq mem (c.input+8) (word c.q.push.peer) p
  · rw [enterPublish,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkPublish _)
  all_goals simp (disch := decide) only [enterPublish_other,m67,m66,m65,m64,advance_other,store_other,advance_known,sp,arg]

end Libp2p.GSSendGraft.RISCV64
