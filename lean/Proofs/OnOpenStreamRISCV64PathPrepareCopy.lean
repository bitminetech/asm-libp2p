import Proofs.OnOpenStreamRISCV64Ranges
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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

open SeenFind (AtByte)

variable {m n h : Machine}


theorem stepPrepareCopy (e : Boundary c p s) (size : loadWord p (allocate c p h) (c.frame+80) = word (bytes c.q)) (l38 : Live c p s t 38) (mem : t.mem = (allocate c p h).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k12 : t.regs.get? .x12 = some (allocation c.q)) :
    ∃ u, Segment c.base c.caller t (prepareCopyPath c) u ∧ Stable p s u ∧ copyArgs c p h u := by
  let m38 := t
  have ptr38 : m38.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have ok38 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read38 : loadWord p m38 (c.frame+16) = c.state := by
    exact keep16 e (t:=m38) (st.same rfl)
  let m39 := advanceRegister c.base 38 m38 .x10 (c.state)
  obtain ⟨h38,l39⟩ := l38.load (j:=39) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok38 (alignRead e ok38) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr38))
    read38 put10 rfl (by decide) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+16,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr38]; rfl
  have lhs39 : m39.regs.get? .x12 = some (allocation c.q) := by
    simp (disch := decide) only [m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have rhs39 : m39.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have ex39 := Observed.RISCV64.execute_add (prepared c.base 39 m39) _ (.Regidx 10) (.Regidx 12) (.Regidx 12) _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs39)) (reg10 _ _ ((prepare_read (by decide)).trans rhs39)) (put12 _ _)
  rw [show (allocation c.q) + (c.state) = c.state+allocation c.q from BitVec.add_comm _ _] at ex39
  let m40 := advanceRegister c.base 39 m39 .x12 (c.state+allocation c.q)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x12 (c.state+allocation c.q) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have ptr40 : m40.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have ok40 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  have read40 : loadWord p m40 (c.frame+24) = c.request := by
    exact keep24 e (t:=m40) (st.same rfl)
  let m41 := advanceRegister c.base 40 m40 .x11 (c.request)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok40 (alignRead e ok40) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put11 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.frame+24,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr40]; rfl
  have src41 : m41.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have ex41 := Observed.RISCV64.execute_addi (prepared c.base 41 m41) _ (.Regidx 11) (.Regidx 11) 40 _
    (reg11 _ _ ((prepare_read (by decide)).trans src41)) (put11 _ _)
  let m42 := advanceRegister c.base 41 m41 .x11 (c.request+40)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x11 (c.request+40) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have ptr42 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have ok42 : c.readable (c.frame+80) 8 := ⟨rfl,.inl (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))⟩
  have read42 : loadWord p m42 (c.frame+80) = word (bytes c.q) := by
    rw [sameRead p (show m42.mem = (allocate c p h).mem from mem)]
    exact size
  let m43 := advanceRegister c.base 42 m42 .x15 (word (bytes c.q))
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.frame) (a:=c.frame+80) (word:=word (bytes c.q)) e
    (.Regidx 2) (.Regidx 15) 80 .x15 id rfl ok42 (alignRead e ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr42))
    read42 put15 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+80,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr42]; rfl
  have ptr43 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have val43 : m43.regs.get? .x15 = some (word (bytes c.q)) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  let m44 := storeAdvanced p c.base 43 m43 (c.frame+88) (word (bytes c.q))
  have ok43 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))
  obtain ⟨h43,l44⟩ := l43.store (j:=44) (word:=word (bytes c.q)) (ptr:=c.frame) (a:=c.frame+88) e
    (.Regidx 15) (.Regidx 2) 88 rfl ok43 (alignWrite e ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr43))
    (reg15 _ _ ((prepare_read (by decide)).trans val43)) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+88,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr43]; rfl
  have ptr44 : m44.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have val44 : m44.regs.get? .x15 = some (word (bytes c.q)) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  let m45 := storeAdvanced p c.base 44 m44 (c.frame+112) (word (bytes c.q))
  have ok44 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,rfl⟩ : c.writable (c.frame+112))
  obtain ⟨h44,l45⟩ := l44.store (j:=45) (word:=word (bytes c.q)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 15) (.Regidx 2) 112 rfl ok44 (alignWrite e ok44) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr44))
    (reg15 _ _ ((prepare_read (by decide)).trans val44)) rfl
  have r44 : Recorded c (event c.base 44 (some (c.frame+112,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr44]; rfl
  have ex45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 45 m45) = .ok 0#64 _ from rfl) (put13 _ _)
  let m46 := advanceRegister c.base 45 m45 .x13 (0#64)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x13 (0#64) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have ptr46 : m46.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have val46 : m46.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  let m47 := storeAdvanced p c.base 46 m46 (c.frame+72) (0#64)
  have ok46 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))
  obtain ⟨h46,l47⟩ := l46.store (j:=47) (word:=0#64) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 13) (.Regidx 2) 72 rfl ok46 (alignWrite e ok46) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr46))
    (reg13 _ _ ((prepare_read (by decide)).trans val46)) rfl
  have r46 : Recorded c (event c.base 46 (some (c.frame+72,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr46]; rfl
  have ptr47 : m47.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have val47 : m47.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  let m48 := storeAdvanced p c.base 47 m47 (c.frame+96) (0#64)
  have ok47 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96))
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (word:=0#64) (ptr:=c.frame) (a:=c.frame+96) e
    (.Regidx 13) (.Regidx 2) 96 rfl ok47 (alignWrite e ok47) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr47))
    (reg13 _ _ ((prepare_read (by decide)).trans val47)) rfl
  have r47 : Recorded c (event c.base 47 (some (c.frame+96,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr47]; rfl
  have ptr48 : m48.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have val48 : m48.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  let m49 := storeAdvanced p c.base 48 m48 (c.frame+104) (0#64)
  have ok48 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,rfl⟩ : c.writable (c.frame+104))
  obtain ⟨h48,l49⟩ := l48.store (j:=49) (word:=0#64) (ptr:=c.frame) (a:=c.frame+104) e
    (.Regidx 13) (.Regidx 2) 104 rfl ok48 (alignWrite e ok48) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr48))
    (reg13 _ _ ((prepare_read (by decide)).trans val48)) rfl
  have r48 : Recorded c (event c.base 48 (some (c.frame+104,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x2).map (fun y => (y + (104#64),8))) = _
    rw [ptr48]; rfl
  have src49 : m49.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 2) (.Regidx 10) 72 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src49)) (put10 _ _)
  let m50 := advanceRegister c.base 49 m49 .x10 (c.frame+72)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x10 (c.frame+72) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  let m51 := enterCopy c.base m50
  obtain ⟨h50,stable⟩ := transferCopy e l50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  refine ⟨m51,r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (r47 (r48 (r49 (r50 (.done _))))))))))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,(storeEq (storeEq (storeEq (storeEq (storeEq mem (c.frame+88) (word (bytes c.q)) p) (c.frame+112) (word (bytes c.q)) p) (c.frame+72) (0#64) p) (c.frame+96) (0#64) p) (c.frame+104) (0#64) p)⟩
  · exact read_put _ _ _
  · unfold m51 enterCopy
    rw [read_put_other _ _ _ _ (by decide),read_put,linkCopy]
  · simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k12,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
