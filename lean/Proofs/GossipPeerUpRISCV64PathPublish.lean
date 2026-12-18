import Proofs.GossipPeerUpRISCV64Ranges
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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

variable {m n : Machine}


theorem stepPublish (e : Boundary c p s)  (l57 : Live c p s t 57) (mem : t.mem = (resolved c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (publishPath c) u ∧ Live c p s u 62 ∧
      u.mem = (storeWord p (resolved c p s) (c.state+peer c.q+80) (indexOf c.q)).mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m57 := t
  have ptr57 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok57 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read57 : loadWord p m57 (c.frame+16) = c.state := by
    exact keep16 e (t:=m57) (st.same rfl)
  let m58 := advanceRegister c.base 57 m57 .x10 (c.state)
  obtain ⟨h57,l58⟩ := l57.load (j:=58) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok57 (alignRead e ok57) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr57))
    read57 put10 rfl (by decide) rfl
  have r57 : Recorded c (event c.base 57 (some (c.frame+16,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr57]; rfl
  have ptr58 : m58.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok58 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  have read58 : loadWord p m58 (c.frame+32) = peer c.q := by
    exact keep32 e (t:=m58) (st.same rfl)
  let m59 := advanceRegister c.base 58 m58 .x14 (peer c.q)
  obtain ⟨h58,l59⟩ := l58.load (j:=59) (ptr:=c.frame) (a:=c.frame+32) (word:=peer c.q) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok58 (alignRead e ok58) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr58))
    read58 put14 rfl (by decide) rfl
  have r58 : Recorded c (event c.base 58 (some (c.frame+32,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr58]; rfl
  have lhs59 : m59.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have rhs59 : m59.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ex59 := Observed.RISCV64.execute_add (prepared c.base 59 m59) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs59)) (reg10 _ _ ((prepare_read (by decide)).trans rhs59)) (put14 _ _)
  rw [show (peer c.q) + (c.state) = c.state+peer c.q from BitVec.add_comm _ _] at ex59
  let m60 := advanceRegister c.base 59 m59 .x14 (c.state+peer c.q)
  obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x14 (c.state+peer c.q) rfl (by decide) rfl ex59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have mem60 : m60.mem = (resolved c p s).mem := mem
  have ptr60 : m60.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok60 : c.readable (c.frame+96) 8 := ⟨rfl,.inl (.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96))⟩
  have read60 : loadWord p m60 (c.frame+96) = indexOf c.q := by
    rw [sameRead p mem60]; exact latest e (resolveMem c p s) (.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96)) (indexOf c.q)
  let m61 := advanceRegister c.base 60 m60 .x13 (indexOf c.q)
  obtain ⟨h60,l61⟩ := l60.load (j:=61) (ptr:=c.frame) (a:=c.frame+96) (word:=indexOf c.q) e
    (.Regidx 2) (.Regidx 13) 96 .x13 id rfl ok60 (alignRead e ok60) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr60))
    read60 put13 rfl (by decide) rfl
  have r60 : Recorded c (event c.base 60 (some (c.frame+96,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr60]; rfl
  have ptr61 : m61.regs.get? .x14 = some (c.state+peer c.q) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have val61 : m61.regs.get? .x13 = some (indexOf c.q) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  let m62 := storeAdvanced p c.base 61 m61 (c.state+peer c.q+80) (indexOf c.q)
  have ok61 : c.writable (c.state+peer c.q+80) := (peerWrite e 80 (by decide) (by decide))
  obtain ⟨h61,l62⟩ := l61.store (j:=62) (word:=indexOf c.q) (ptr:=c.state+peer c.q) (a:=c.state+peer c.q+80) e
    (.Regidx 13) (.Regidx 14) 80 rfl ok61 (alignWrite e ok61) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr61))
    (reg13 _ _ ((prepare_read (by decide)).trans val61)) rfl
  have r61 : Recorded c (event c.base 61 (some (c.state+peer c.q+80,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x14).map (fun y => (y + (80#64),8))) = _
    rw [ptr61]; rfl
  have mem61 : m61.mem = (resolved c p s).mem := mem
  refine ⟨m62,r57 (r58 (r59 (r60 (r61 (.done _))))),l62,(storeEq mem61 (c.state+peer c.q+80) (indexOf c.q) p),?_⟩
  · simp (disch := decide) only [m62,m61,m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.GossipPeerUp.RISCV64
