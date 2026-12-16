import Proofs.GSSendIdsRISCV64Parts
noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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
    {a d : Word} (h : Loop d c p s t 49 a (bytes c p s)) :
    ∃ u, Segment c.base c.caller t (queuePhase c) u ∧ PublishArgs c p s u := by
  let m49 := t
  obtain ⟨l49,sp,_,_,_,mem⟩ := h
  have rd49 : loadWord p m49 (c.frame+8) = c.state := by
    rw [sameRead p mem]
    refine (Delta.read e (bytesDelta e nz) (fun _ w => .inl w) (fun _ h =>
      .inr (.inl (framePart e (i:=8) (by decide) h))) ?_).trans (pointers e z).1
    exact fun x h w => e.disjoint x w (framePart e (i:=8) (by decide) h)
  have p49 : m49.regs.get? .x2 = some (c.frame) := sp
  have ok49 : c.readable (c.frame+8) 8 := ⟨rfl,(.inl (.inl (.inr (.inl rfl))))⟩
  let m50 := advanceRegister c.base 49 m49 .x10 (c.state)
  obtain ⟨h49,l50⟩ := l49.load (j:=50) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok49 (alignRead e ok49) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p49)) rd49 put10 rfl (by decide) rfl
  have r49 : Recorded c (event c.base 49 (some (c.frame+8,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p49]; rfl
  have rd50 : loadWord p m50 (c.frame+16) = c.input := by
    rw [sameRead p (show m50.mem = (bytes c p s).mem from mem)]
    refine (Delta.read e (bytesDelta e nz) (fun _ w => .inl w) (fun _ h =>
      .inr (.inl (framePart e (i:=16) (by decide) h))) ?_).trans (pointers e z).2
    exact fun x h w => e.disjoint x w (framePart e (i:=16) (by decide) h)
  have p50 : m50.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m50,go_other,proceeded,redirected,advance_other,store_other,advance_known,m49,sp]
  have ok50 : c.readable (c.frame+16) 8 := ⟨rfl,(.inl (.inl (.inr (.inr (.inl rfl)))))⟩
  let m51 := advanceRegister c.base 50 m50 .x11 (c.input)
  obtain ⟨h50,l51⟩ := l50.load (j:=51) (ptr:=c.frame) (a:=c.frame+16) (word:=c.input) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok50 (alignRead e ok50) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p50)) rd50 put11 rfl (by decide) rfl
  have r50 : Recorded c (event c.base 50 (some (c.frame+16,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p50]; rfl
  have rd51 : loadWord p m51 (c.input+40) = word c.q.push.peer := by
    rw [sameRead p (show m51.mem = (bytes c p s).mem from mem)]; exact bytesPeer e z nz
  have p51 : m51.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m51,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m50,m49]
  have ok51 : c.readable (c.input+40) 8 := ⟨rfl,(.inr (.inl rfl))⟩
  let m52 := advanceRegister c.base 51 m51 .x13 (word c.q.push.peer)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.input) (a:=c.input+40) (word:=word c.q.push.peer) e
    (.Regidx 11) (.Regidx 13) 40 .x13 id rfl ok51 (alignRead e ok51) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p51)) rd51 put13 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.input+40,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x11).map (fun x => (x + (40#64),8))) = _
    rw [p51]; rfl
  have ptr52 : m52.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m52,m51,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m50,m49]
  have src52 : m52.regs.get? .x13 = some (word c.q.push.peer) := advance_known _ _ _ _ _ (by decide)
  have ok52 : c.writable (c.input+8) := w8 c
  let m53 := storeAdvanced p c.base 52 m52 (c.input+8) (word c.q.push.peer)
  obtain ⟨h52,l53⟩ := l52.store (j:=53) (word:=word c.q.push.peer) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 13) (.Regidx 11) 8 rfl ok52 (alignWrite e ok52) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr52))
    (reg13 _ _ ((prepare_read (by decide)).trans src52)) rfl
  have r52 : Recorded c (event c.base 52 (some (c.input+8,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [ptr52]; rfl
  obtain ⟨call,st⟩ := transferPublish e l53
  have r53 : Recorded c (event c.base 53) m53 (enterPublish c.base m53) := call.recorded rfl
  refine ⟨_,r49 ( r50 ( r51 ( r52 ( r53 ( .done _))))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [fillEq]
    exact storeEq mem (c.input+8) (word c.q.push.peer) p
  · rw [enterPublish,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkPublish _)
  all_goals simp (disch := decide) only [enterPublish_other,m53,m52,m51,m50,m49,advance_other,store_other,advance_known,sp]

end Libp2p.GSSendIds.RISCV64
