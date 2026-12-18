import Proofs.OnPartialSendRISCV64Matrix
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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



theorem subscribe (e : Boundary c p s) (good : connected c.q) (hit : found c.q)
    (l35 : Live c p s t 35) (mem : t.mem = (located c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (val : t.regs.get? .x13 = some (topic c.q)) :
    ∃ u, Segment c.base c.caller t (subscriptionPath c) u ∧
      Live c p s u (if c.q.membership &&& 8 = 0#64 then 51 else 48) ∧
      u.mem = (located c p s).mem ∧ u.regs.get? .x2 = some c.frame := by
  let m35 := t
  have delta : Delta p c.localMem.Contains s m35 := (localChange e (locatedTail e)).same mem
  have ptr35 : m35.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ok35 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (ok16 c)⟩
  have read35 : loadWord p m35 (c.frame+16) = c.state := by
    rw [sameRead p mem]; exact keep16 e (rest (locatedTail e))
  let m36 := advanceRegister c.base 35 m35 .x10 (c.state)
  obtain ⟨h35,l36⟩ := l35.load (j:=36) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok35 (alignRead e ok35) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr35))
    read35 put10 rfl (by decide) rfl
  have r35 : Recorded c (event c.base 35 (some (c.frame+16,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr35]; rfl
  have ptr36 : m36.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ok36 : c.readable (c.frame+40) 8  := ⟨rfl,.inl (ok40 c)⟩
  have read36 : loadWord p m36 (c.frame+40) = peer c.q := by
    rw [sameRead p (show m36.mem = _ from mem)]; exact peerLoad e
  let m37 := advanceRegister c.base 36 m36 .x14 (peer c.q)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=c.frame) (a:=c.frame+40) (word:=peer c.q) e
    (.Regidx 2) (.Regidx 14) 40 .x14 id rfl ok36 (alignRead e ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr36))
    read36 put14 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+40,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr36]; rfl
  have ptr37 : m37.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ok37 : c.readable (c.state+1352) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))⟩
  have read37 : loadWord p m37 (c.state+1352) = word c.q.key.entries.length := by
    exact (readFixed e 1352 (by decide) (delta.same rfl)).trans e.inputs.topics
  let m38 := advanceRegister c.base 37 m37 .x15 (word c.q.key.entries.length)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=c.state) (a:=c.state+1352) (word:=word c.q.key.entries.length) e
    (.Regidx 10) (.Regidx 15) 1352 .x15 id rfl ok37 (alignRead e ok37) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr37))
    read37 put15 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (c.state+1352,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x10).map (fun y => (y + (1352#64),8))) = _
    rw [ptr37]; rfl
  have lhs38 : m38.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have rhs38 : m38.regs.get? .x15 = some (word c.q.key.entries.length) := by
    simp (disch := decide) only [m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ex38 := ShellSize.RISCV64.execute_multiply (prepared c.base 38 m38) (.Regidx 14) (.Regidx 15) (.Regidx 14) _ _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs38)) (reg15 _ _ ((prepare_read (by decide)).trans rhs38)) (put14 _ _)
  let m39 := advanceRegister c.base 38 m38 .x14 (peer c.q * word c.q.key.entries.length)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x14 (peer c.q * word c.q.key.entries.length) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have lhs39 : m39.regs.get? .x14 = some (peer c.q * word c.q.key.entries.length) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have rhs39 : m39.regs.get? .x13 = some (topic c.q) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ex39 := Observed.RISCV64.execute_add (prepared c.base 39 m39) _ (.Regidx 13) (.Regidx 14) (.Regidx 13) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs39)) (reg13 _ _ ((prepare_read (by decide)).trans rhs39)) (put13 _ _)
  let m40 := advanceRegister c.base 39 m39 .x13 (peer c.q * word c.q.key.entries.length + topic c.q)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x13 (peer c.q * word c.q.key.entries.length + topic c.q) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have ex40 := Observed.RISCV64.execute_addi (prepared c.base 40 m40) _ (.Regidx 0) (.Regidx 16) 64 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 40 m40) = .ok 0#64 _ from rfl) (put16 _ _)
  let m41 := advanceRegister c.base 40 m40 .x16 (64#64)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x16 (64#64) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have lhs41 : m41.regs.get? .x13 = some ((peer c.q * word c.q.key.entries.length + topic c.q)) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have rhs41 : m41.regs.get? .x16 = some (64#64) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ex41 := ShellSize.RISCV64.execute_multiply (prepared c.base 41 m41) (.Regidx 13) (.Regidx 16) (.Regidx 13) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs41)) (reg16 _ _ ((prepare_read (by decide)).trans rhs41)) (put13 _ _)
  let m42 := advanceRegister c.base 41 m41 .x13 ((peer c.q * word c.q.key.entries.length + topic c.q) * 64#64)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x13 ((peer c.q * word c.q.key.entries.length + topic c.q) * 64#64) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have ptr42 : m42.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ok42 : c.readable (c.state+1360) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))⟩
  have read42 : loadWord p m42 (c.state+1360) = word c.q.matrix := by
    exact (readFixed e 1360 (by decide) (delta.same rfl)).trans e.inputs.matrix
  let m43 := advanceRegister c.base 42 m42 .x15 (word c.q.matrix)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.state) (a:=c.state+1360) (word:=word c.q.matrix) e
    (.Regidx 10) (.Regidx 15) 1360 .x15 id rfl ok42 (alignRead e ok42) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr42))
    read42 put15 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.state+1360,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x10).map (fun y => (y + (1360#64),8))) = _
    rw [ptr42]; rfl
  have lhs43 : m43.regs.get? .x13 = some ((peer c.q * word c.q.key.entries.length + topic c.q) * 64#64) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have rhs43 : m43.regs.get? .x15 = some (word c.q.matrix) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ex43 := Observed.RISCV64.execute_add (prepared c.base 43 m43) _ (.Regidx 15) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs43)) (reg15 _ _ ((prepare_read (by decide)).trans rhs43)) (put13 _ _)
  let m44 := advanceRegister c.base 43 m43 .x13 ((peer c.q * word c.q.key.entries.length + topic c.q) * 64#64 + word c.q.matrix)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x13 ((peer c.q * word c.q.key.entries.length + topic c.q) * 64#64 + word c.q.matrix) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have lhs44 : m44.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have rhs44 : m44.regs.get? .x13 = some (((peer c.q * word c.q.key.entries.length + topic c.q) * 64#64 + word c.q.matrix)) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ex44 := Observed.RISCV64.execute_add (prepared c.base 44 m44) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs44)) (reg13 _ _ ((prepare_read (by decide)).trans rhs44)) (put13 _ _)
  let m45 := advanceRegister c.base 44 m44 .x13 (c.state + ((peer c.q * word c.q.key.entries.length + topic c.q) * 64#64 + word c.q.matrix))
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x13 (c.state + ((peer c.q * word c.q.key.entries.length + topic c.q) * 64#64 + word c.q.matrix)) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have ptr45 : m45.regs.get? .x13 = some (topicAddr c.state c.q) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ok45 : c.readable (topicAddr c.state c.q) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨good,hit,rfl⟩)))))))))))⟩
  have read45 : loadWord p m45 (topicAddr c.state c.q) = c.q.membership := by
    exact membershipLoad e good hit (delta.same rfl)
  let m46 := advanceRegister c.base 45 m45 .x13 (c.q.membership)
  obtain ⟨h45,l46⟩ := l45.load (j:=46) (ptr:=topicAddr c.state c.q) (a:=topicAddr c.state c.q) (word:=c.q.membership) e
    (.Regidx 13) (.Regidx 13) 0 .x13 id rfl ok45 (alignRead e ok45) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans ptr45))
    read45 put13 rfl (by decide) rfl
  have r45 : Recorded c (event c.base 45 (some (topicAddr c.state c.q,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x13).map (fun y => (y + (0#64),8))) = _
    rw [ptr45]; simp
  have src46 : m46.regs.get? .x13 = some (c.q.membership) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  have ex46 := ShellSize.RISCV64.execute_andi (prepared c.base 46 m46) _ (.Regidx 13) (.Regidx 13) 8 _
    (reg13 _ _ ((prepare_read (by decide)).trans src46)) (put13 _ _)
  let m47 := advanceRegister c.base 46 m46 .x13 (c.q.membership &&& 8)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x13 (c.q.membership &&& 8) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have bl : m47.regs.get? .x13 = some (c.q.membership &&& 8) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl
  let m48 := go c.base 47 51 m47 (c.q.membership &&& 8 = 0#64)
  obtain ⟨h47,l48⟩ := l47.choose (j:=51) (k:=48) e rfl (c.q.membership &&& 8 = 0#64) (branch47 e l47 bl)
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  refine ⟨m48,r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (r47 (.done _))))))))))))),l48,(go_mem _ _ _ _ _).trans mem,?_⟩
  · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,val,topicAddr,BitVec.add_zero] <;> rfl

end Libp2p.OnPartialSend.RISCV64
