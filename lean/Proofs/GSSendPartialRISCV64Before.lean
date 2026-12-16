import Proofs.GSSendPartialRISCV64Resume
import Proofs.GSSendPartialRISCV64Measure
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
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



theorem reserveRun (e : Boundary c p s) {d : Word}
    (h : Counting d c p s t 16 0 (rpc c.q).length (buffered c p s)) :
    ∃ u, Segment c.base c.caller t (reservePhase c) u ∧ ReserveArgs c p s u := by
  let m16 := t
  obtain ⟨l16,state,_,sp,xreg,areg,mem⟩ := h
  have rd : loadWord p m16 (c.frame+16) = c.input := by rw [sameRead p mem]; exact spillInput e
  have p16 : m16.regs.get? .x2 = some (c.frame) := sp
  have ok16 : c.readable (c.frame+16) 8 := ⟨rfl,(.inl (.inl (.inr (.inr (.inl rfl)))))⟩
  let m17 := advanceRegister c.base 16 m16 .x11 (c.input)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+16) (word:=c.input) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p16)) rd put11 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+16,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p16]; rfl
  have arg : m17.regs.get? .x11 = some c.input := advance_known _ _ _ _ _ (by decide)
  have ptr17 : m17.regs.get? .x11 = some c.input := arg
  have src17 : m17.regs.get? .x13 = some ((rpc c.q).length) := by rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)];exact areg
  have ok17 : c.writable (c.input+16) := w16 c
  let m18 := storeAdvanced p c.base 17 m17 (c.input+16) ((rpc c.q).length)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (word:=(rpc c.q).length) (ptr:=c.input) (a:=c.input+16) e
    (.Regidx 13) (.Regidx 11) 16 rfl ok17 (alignWrite e ok17) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr17))
    (reg13 _ _ ((prepare_read (by decide)).trans src17)) rfl
  have r17 : Recorded c (event c.base 17 (some (c.input+16,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [ptr17]; rfl
  have add18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) _
    (.Regidx 0) (.Regidx 12) (10) (0) rfl (put12 _ _)
  let m19 := advanceRegister c.base 18 m18 .x12 (10)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x12 (10) rfl (by decide) rfl add18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have ptr19 : m19.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m19,m18,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m17,arg]
  have src19 : m19.regs.get? .x12 = some (10) := advance_known _ _ _ _ _ (by decide)
  have ok19 : c.writable (c.input+24) := w24 c
  let m20 := storeAdvanced p c.base 19 m19 (c.input+24) (10)
  obtain ⟨h19,l20⟩ := l19.store (j:=20) (word:=10) (ptr:=c.input) (a:=c.input+24) e
    (.Regidx 12) (.Regidx 11) 24 rfl ok19 (alignWrite e ok19) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr19))
    (reg12 _ _ ((prepare_read (by decide)).trans src19)) rfl
  have r19 : Recorded c (event c.base 19 (some (c.input+24,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x11).map (fun x => (x + (24#64),8))) = _
    rw [ptr19]; rfl
  obtain ⟨call,st⟩ := transferReserve e l20
  have r20 : Recorded c (event c.base 20) m20 (enterReserve c.base m20) := call.recorded rfl
  refine ⟨_,r16 ( r17 ( r18 ( r19 ( r20 ( .done _))))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [savedEq,sized]
    exact storeEq (storeEq mem (c.input+16) (rpc c.q).length p) (c.input+24) 10 p
  · rw [enterReserve,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkReserve _)
  all_goals simp (disch := decide) only [enterReserve_other,m20,m19,m18,m17,m16,advance_other,store_other,advance_known,sp,state,arg]

theorem beforeRun (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (before c) t ∧ ReserveArgs c p s t := by
  obtain ⟨_,a,h⟩ := beginHeader e
  obtain ⟨_,_,b,g⟩ := measureRun e c.q.parts h (startRoom e.valid _) e.inputs.desc
  simp only [show (0 : Word) = 0#64 from rfl,BitVec.zero_add] at g
  obtain ⟨u,p2,h2⟩ := reserveRun e g
  exact ⟨u,(a.append b).append p2,h2⟩

end Libp2p.GSSendPartial.RISCV64
