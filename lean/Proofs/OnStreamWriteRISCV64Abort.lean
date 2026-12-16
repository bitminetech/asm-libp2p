import Proofs.OnStreamWriteRISCV64Result
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

variable {z : Machine}

theorem issueAbort (e : Boundary c p s) (check : CheckMem c p s z) (bad : Reject c.q)
    (l29 : Live c p s t 29) (sp : t.regs.get? .x2 = some c.frame)
    (mem : t.mem = (beforeAbort c p z).mem) (d : Delta p c.rest (spills c p s) t) :
    ∃ u, AbortRun c p t u ∧ Live c p s u 35 ∧
      u.mem = (abort c p (beforeAbort c p z)).mem ∧ u.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) u := by
  let m29 := t
  have ex29 := Observed.RISCV64.execute_addi (prepared c.base 29 m29) _ (.Regidx 0) (.Regidx 13) 4 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 29 m29) = .ok 0#64 _ from rfl) (put13 _ _)
  let m30 := advanceRegister c.base 29 m29 .x13 (4#64)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x13 (4#64) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have ptr30 : m30.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m30,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m29,sp]
  have val30 : m30.regs.get? .x13 = some (4#64) := by
    simp (disch := decide) only [m30,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m29,sp]
  let m31 := storeAdvanced p c.base 30 m30 (c.frame+72) (4#64)
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (word:=4#64) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 13) (.Regidx 2) 72 rfl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))) : c.writable (c.frame+72)) (alignWrite e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))) : c.writable (c.frame+72))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr30))
    (reg13 _ _ ((prepare_read (by decide)).trans val30)) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+72,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr30]; rfl
  have changes : Delta p c.rest (spills c p s) m31 :=
    (putTail e d 72 (by decide) (by decide) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))) : c.writable (c.frame+72)) 4).same rfl
  have ptr31 : m31.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m31,m30,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m29,sp]
  have ok31 : c.readable (c.frame+16) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read31 : loadWord p m31 (c.frame+16) = c.state := by
    exact keep16 e changes
  let m32 := advanceRegister c.base 31 m31 .x10 (c.state)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok31 (alignRead e ok31) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr31))
    read31 put10 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame+16,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr31]; rfl
  have src32 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m29,sp]
  have ex32 := Observed.RISCV64.execute_addi (prepared c.base 32 m32) _ (.Regidx 2) (.Regidx 11) 56 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src32)) (put11 _ _)
  let m33 := advanceRegister c.base 32 m32 .x11 (c.frame+56)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x11 (c.frame+56) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have ptr33 : m33.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m33,m32,m31,m30,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m29,sp]
  have ok33 : c.readable (c.frame+32) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read33 : loadWord p m33 (c.frame+32) = c.actions := by
    exact keep32 e changes
  let m34 := advanceRegister c.base 33 m33 .x12 (c.actions)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok33 (alignRead e ok33) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr33))
    read33 put12 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.frame+32,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr33]; rfl
  let m35 := enterAbort c.base m34
  obtain ⟨h34,stable⟩ := transferAbort e l34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have atCall : Args c m35 (c.base-1808) (c.base+140) (c.frame+56) c.actions := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · unfold m35; rw [enterAbort,read_put_other _ _ _ _ (by decide),read_put,linkAbort]
    all_goals simp (disch := decide) only [m35,m34,m33,m32,m31,m30,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m29,sp]
  have key : m35.mem = (storeWord p (beforeAbort c p z) (c.frame+72) 4).mem :=
    storeEq mem (c.frame+72) 4 p
  have entry := e.abortEntry bad z m35 check stable atCall key
  obtain ⟨v,run,st,pc,stack,_,_,out,foot,_⟩ := StreamAbort.RISCV64.verified entry
  have delta := (changes.same (show m35.mem = m31.mem from rfl)).chain
    (show Delta p c.abort.owned m35 v from foot) (e.abortWrites bad)
  have live : Live c p s v 35 := ⟨stable.trans
    ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩,
    keepImage e (ownedChange e delta) (fun _ h => h),pc⟩
  refine ⟨v,?_,live,out.trans (abortEq c.abort p key),stack,delta⟩
  rw [AbortRun,if_pos bad]
  exact ⟨m35,r29 (r30 (r31 (r32 (r33 (r34 (.done _)))))),entry,run⟩

end Libp2p.OnStreamWrite.RISCV64
