import Proofs.OnOpenStreamRISCV64Write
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


theorem stepReport (e : Boundary c p s) (fit : ShellEvent.Fits (action c.q)) (why : Word)
    (offset : loadWord p m (c.actions+8) = word c.q.offset)
    (count : loadWord p m (c.actions+16) = word (c.q.used+32))
    (reason : loadWord p m (c.frame+40) = why)
    (l76 : Live c p s t 76) (mem : t.mem = m.mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (reportPath c) u ∧ Live c p s u 87 ∧
      u.mem = (storeWord p (storeWord p m (ShellEvent.dest c.actions (action c.q)+16) c.q.tag) (ShellEvent.dest c.actions (action c.q)+24) why).mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m76 := t
  have ptr76 : m76.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok76 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  have read76 : loadWord p m76 (c.frame+32) = c.actions := by
    exact keep32 e (t:=m76) (st.same rfl)
  let m77 := advanceRegister c.base 76 m76 .x14 (c.actions)
  obtain ⟨h76,l77⟩ := l76.load (j:=77) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok76 (alignRead e ok76) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr76))
    read76 put14 rfl (by decide) rfl
  have r76 : Recorded c (event c.base 76 (some (c.frame+32,8))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr76]; rfl
  have ptr77 : m77.regs.get? .x14 = some (c.actions) := by
    simp (disch := decide) only [m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok77 : c.readable (c.actions+8) 8 := ⟨rfl,.inl (actionHeader e 8 (by decide) (by decide))⟩
  have read77 : loadWord p m77 (c.actions+8) = word c.q.offset := by
    rw [sameRead p (show m77.mem = (m).mem from mem)]
    exact offset
  let m78 := advanceRegister c.base 77 m77 .x15 (word c.q.offset)
  obtain ⟨h77,l78⟩ := l77.load (j:=78) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.offset) e
    (.Regidx 14) (.Regidx 15) 8 .x15 id rfl ok77 (alignRead e ok77) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr77))
    read77 put15 rfl (by decide) rfl
  have r77 : Recorded c (event c.base 77 (some (c.actions+8,8))) m77 m78 := by
    apply h77.recorded
    change event c.base 77 ((m77.regs.get? .x14).map (fun y => (y + (8#64),8))) = _
    rw [ptr77]; rfl
  have ptr78 : m78.regs.get? .x14 = some (c.actions) := by
    simp (disch := decide) only [m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok78 : c.readable (c.actions+16) 8 := ⟨rfl,.inl (actionHeader e 16 (by decide) (by decide))⟩
  have read78 : loadWord p m78 (c.actions+16) = word (c.q.used+32) := by
    rw [sameRead p (show m78.mem = (m).mem from mem)]
    exact count
  let m79 := advanceRegister c.base 78 m78 .x16 (word (c.q.used+32))
  obtain ⟨h78,l79⟩ := l78.load (j:=79) (ptr:=c.actions) (a:=c.actions+16) (word:=word (c.q.used+32)) e
    (.Regidx 14) (.Regidx 16) 16 .x16 id rfl ok78 (alignRead e ok78) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr78))
    read78 put16 rfl (by decide) rfl
  have r78 : Recorded c (event c.base 78 (some (c.actions+16,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x14).map (fun y => (y + (16#64),8))) = _
    rw [ptr78]; rfl
  have lhs79 : m79.regs.get? .x14 = some (c.actions) := by
    simp (disch := decide) only [m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have rhs79 : m79.regs.get? .x15 = some (word c.q.offset) := by
    simp (disch := decide) only [m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ex79 := Observed.RISCV64.execute_add (prepared c.base 79 m79) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs79)) (reg15 _ _ ((prepare_read (by decide)).trans rhs79)) (put14 _ _)
  let m80 := advanceRegister c.base 79 m79 .x14 (c.actions + word c.q.offset)
  obtain ⟨h79,l80⟩ := l79.writeReg (j:=80) e .x14 (c.actions + word c.q.offset) rfl (by decide) rfl ex79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  have lhs80 : m80.regs.get? .x14 = some (c.actions + word c.q.offset) := by
    simp (disch := decide) only [m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have rhs80 : m80.regs.get? .x16 = some (word (c.q.used+32)) := by
    simp (disch := decide) only [m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ex80 := Observed.RISCV64.execute_add (prepared c.base 80 m80) _ (.Regidx 16) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs80)) (reg16 _ _ ((prepare_read (by decide)).trans rhs80)) (put14 _ _)
  let m81 := advanceRegister c.base 80 m80 .x14 (c.actions + word c.q.offset + word (c.q.used+32))
  obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x14 (c.actions + word c.q.offset + word (c.q.used+32)) rfl (by decide) rfl ex80
  have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
  have src81 : m81.regs.get? .x14 = some (c.actions + word c.q.offset + word (c.q.used+32)) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ex81 := Observed.RISCV64.execute_addi (prepared c.base 81 m81) _ (.Regidx 14) (.Regidx 14) 4064 _
    (reg14 _ _ ((prepare_read (by decide)).trans src81)) (put14 _ _)
  have dst : c.actions + word c.q.offset + word (c.q.used+32) + sign_extend (m:=64) (4064 : BitVec 12) = ShellEvent.dest c.actions (action c.q) := by
    change c.actions + word c.q.offset + word (c.q.used+32) + 18446744073709551584#64 = c.actions + word (c.q.offset+c.q.used)
    unfold word
    rw [BitVec.ofNat_add,BitVec.ofNat_add]
    bv_omega
  rw [dst] at ex81
  let m82 := advanceRegister c.base 81 m81 .x14 (ShellEvent.dest c.actions (action c.q))
  obtain ⟨h81,l82⟩ := l81.writeReg (j:=82) e .x14 (ShellEvent.dest c.actions (action c.q)) rfl (by decide) rfl ex81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  have ptr82 : m82.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok82 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  have read82 : loadWord p m82 (c.frame+24) = c.request := by
    exact keep24 e (t:=m82) (st.same rfl)
  let m83 := advanceRegister c.base 82 m82 .x11 (c.request)
  obtain ⟨h82,l83⟩ := l82.load (j:=83) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok82 (alignRead e ok82) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr82))
    read82 put11 rfl (by decide) rfl
  have r82 : Recorded c (event c.base 82 (some (c.frame+24,8))) m82 m83 := by
    apply h82.recorded
    change event c.base 82 ((m82.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr82]; rfl
  have ptr83 : m83.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok83 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read83 : loadWord p m83 (c.request+24) = c.q.tag := by
    exact (requestAt e (ownedChange e (t:=m83) (st.same rfl)) 24 (by decide)).trans e.inputs.tag
  let m84 := advanceRegister c.base 83 m83 .x13 (c.q.tag)
  obtain ⟨h83,l84⟩ := l83.load (j:=84) (ptr:=c.request) (a:=c.request+24) (word:=c.q.tag) e
    (.Regidx 11) (.Regidx 13) 24 .x13 id rfl ok83 (alignRead e ok83) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr83))
    read83 put13 rfl (by decide) rfl
  have r83 : Recorded c (event c.base 83 (some (c.request+24,8))) m83 m84 := by
    apply h83.recorded
    change event c.base 83 ((m83.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr83]; rfl
  have ptr84 : m84.regs.get? .x14 = some (ShellEvent.dest c.actions (action c.q)) := by
    simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have val84 : m84.regs.get? .x13 = some (c.q.tag) := by
    simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m85 := storeAdvanced p c.base 84 m84 (ShellEvent.dest c.actions (action c.q)+16) (c.q.tag)
  have ok84 : c.writable (ShellEvent.dest c.actions (action c.q)+16) := (actionWrite e fit 16 (by decide) (by decide))
  obtain ⟨h84,l85⟩ := l84.store (j:=85) (word:=c.q.tag) (ptr:=ShellEvent.dest c.actions (action c.q)) (a:=ShellEvent.dest c.actions (action c.q)+16) e
    (.Regidx 13) (.Regidx 14) 16 rfl ok84 (alignWrite e ok84) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr84))
    (reg13 _ _ ((prepare_read (by decide)).trans val84)) rfl
  have r84 : Recorded c (event c.base 84 (some (ShellEvent.dest c.actions (action c.q)+16,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x14).map (fun y => (y + (16#64),8))) = _
    rw [ptr84]; rfl
  have ptr85 : m85.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok85 : c.readable (c.frame+40) 8 := ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩
  have read85 : loadWord p m85 (c.frame+40) = why := by
    have a := preserved e (m:=m84) (a:=c.frame+40) ok84
      (fun _ g => .inl (framePart e (i:=40) (by decide) g))
      (fun _ g w => e.reserved _ (framePart e (i:=40) (by decide) g)
        (.inr (.inl (payload e fit 16 (by decide) w)))) c.q.tag
    exact a.trans ((congrFun (sameRead p (show m84.mem = m.mem from mem)) _).trans reason)
  let m86 := advanceRegister c.base 85 m85 .x13 (why)
  obtain ⟨h85,l86⟩ := l85.load (j:=86) (ptr:=c.frame) (a:=c.frame+40) (word:=why) e
    (.Regidx 2) (.Regidx 13) 40 .x13 id rfl ok85 (alignRead e ok85) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr85))
    read85 put13 rfl (by decide) rfl
  have r85 : Recorded c (event c.base 85 (some (c.frame+40,8))) m85 m86 := by
    apply h85.recorded
    change event c.base 85 ((m85.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr85]; rfl
  have ptr86 : m86.regs.get? .x14 = some (ShellEvent.dest c.actions (action c.q)) := by
    simp (disch := decide) only [m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have val86 : m86.regs.get? .x13 = some (why) := by
    simp (disch := decide) only [m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m87 := storeAdvanced p c.base 86 m86 (ShellEvent.dest c.actions (action c.q)+24) (why)
  have ok86 : c.writable (ShellEvent.dest c.actions (action c.q)+24) := (actionWrite e fit 24 (by decide) (by decide))
  obtain ⟨h86,l87⟩ := l86.store (j:=87) (word:=why) (ptr:=ShellEvent.dest c.actions (action c.q)) (a:=ShellEvent.dest c.actions (action c.q)+24) e
    (.Regidx 13) (.Regidx 14) 24 rfl ok86 (alignWrite e ok86) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr86))
    (reg13 _ _ ((prepare_read (by decide)).trans val86)) rfl
  have r86 : Recorded c (event c.base 86 (some (ShellEvent.dest c.actions (action c.q)+24,8))) m86 m87 := by
    apply h86.recorded
    change event c.base 86 ((m86.regs.get? .x14).map (fun y => (y + (24#64),8))) = _
    rw [ptr86]; rfl
  refine ⟨m87,r76 (r77 (r78 (r79 (r80 (r81 (r82 (r83 (r84 (r85 (r86 (.done _))))))))))),l87,(storeEq (storeEq mem (ShellEvent.dest c.actions (action c.q)+16) (c.q.tag) p) (ShellEvent.dest c.actions (action c.q)+24) (why) p),?_⟩
  · simp (disch := decide) only [m87,m86,m85,m84,m83,m82,m81,m80,m79,m78,m77,m76,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
