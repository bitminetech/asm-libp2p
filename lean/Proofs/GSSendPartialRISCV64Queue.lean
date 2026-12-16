import Proofs.GSSendPartialRISCV64Parts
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



theorem queueRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {a d : Word} (h : Loop d c p s t 53 a (bytes c p s)) :
    ∃ u, Segment c.base c.caller t (queuePhase c) u ∧ PublishArgs c p s u := by
  let m53 := t
  obtain ⟨l53,sp,_,_,_,mem⟩ := h
  have rd53 : loadWord p m53 (c.frame+8) = c.state := by
    rw [sameRead p mem]
    refine (Delta.read e (bytesDelta e nz) (fun _ w => .inl w) (fun _ h =>
      .inr (.inl (framePart e (i:=8) (by decide) h))) ?_).trans (pointers e z).1
    exact fun x h w => e.disjoint x w (framePart e (i:=8) (by decide) h)
  have p53 : m53.regs.get? .x2 = some (c.frame) := sp
  have ok53 : c.readable (c.frame+8) 8 := ⟨rfl,(.inl (.inl (.inr (.inl rfl))))⟩
  let m54 := advanceRegister c.base 53 m53 .x10 (c.state)
  obtain ⟨h53,l54⟩ := l53.load (j:=54) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok53 (alignRead e ok53) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p53)) rd53 put10 rfl (by decide) rfl
  have r53 : Recorded c (event c.base 53 (some (c.frame+8,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p53]; rfl
  have rd54 : loadWord p m54 (c.frame+16) = c.input := by
    rw [sameRead p (show m54.mem = (bytes c p s).mem from mem)]
    refine (Delta.read e (bytesDelta e nz) (fun _ w => .inl w) (fun _ h =>
      .inr (.inl (framePart e (i:=16) (by decide) h))) ?_).trans (pointers e z).2
    exact fun x h w => e.disjoint x w (framePart e (i:=16) (by decide) h)
  have p54 : m54.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m54,go_other,proceeded,redirected,advance_other,store_other,advance_known,m53,sp]
  have ok54 : c.readable (c.frame+16) 8 := ⟨rfl,(.inl (.inl (.inr (.inr (.inl rfl)))))⟩
  let m55 := advanceRegister c.base 54 m54 .x11 (c.input)
  obtain ⟨h54,l55⟩ := l54.load (j:=55) (ptr:=c.frame) (a:=c.frame+16) (word:=c.input) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok54 (alignRead e ok54) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p54)) rd54 put11 rfl (by decide) rfl
  have r54 : Recorded c (event c.base 54 (some (c.frame+16,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p54]; rfl
  have rd55 : loadWord p m55 (c.input+40) = word c.q.push.peer := by
    rw [sameRead p (show m55.mem = (bytes c p s).mem from mem)]; exact bytesPeer e z nz
  have p55 : m55.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m55,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m54,m53]
  have ok55 : c.readable (c.input+40) 8 := ⟨rfl,(.inr (.inl rfl))⟩
  let m56 := advanceRegister c.base 55 m55 .x13 (word c.q.push.peer)
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=c.input) (a:=c.input+40) (word:=word c.q.push.peer) e
    (.Regidx 11) (.Regidx 13) 40 .x13 id rfl ok55 (alignRead e ok55) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p55)) rd55 put13 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (c.input+40,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x11).map (fun x => (x + (40#64),8))) = _
    rw [p55]; rfl
  have ptr56 : m56.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m56,m55,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m54,m53]
  have src56 : m56.regs.get? .x13 = some (word c.q.push.peer) := advance_known _ _ _ _ _ (by decide)
  have ok56 : c.writable (c.input+8) := w8 c
  let m57 := storeAdvanced p c.base 56 m56 (c.input+8) (word c.q.push.peer)
  obtain ⟨h56,l57⟩ := l56.store (j:=57) (word:=word c.q.push.peer) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 13) (.Regidx 11) 8 rfl ok56 (alignWrite e ok56) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr56))
    (reg13 _ _ ((prepare_read (by decide)).trans src56)) rfl
  have r56 : Recorded c (event c.base 56 (some (c.input+8,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [ptr56]; rfl
  obtain ⟨call,st⟩ := transferPublish e l57
  have r57 : Recorded c (event c.base 57) m57 (enterPublish c.base m57) := call.recorded rfl
  refine ⟨_,r53 ( r54 ( r55 ( r56 ( r57 ( .done _))))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [fillEq]
    exact storeEq mem (c.input+8) (word c.q.push.peer) p
  · rw [enterPublish,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkPublish _)
  all_goals simp (disch := decide) only [enterPublish_other,m57,m56,m55,m54,m53,advance_other,store_other,advance_known,sp]

end Libp2p.GSSendPartial.RISCV64
