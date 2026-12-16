import Proofs.ScoreDuplicateRISCV64Check
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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



theorem newPeer (e : Boundary c p s) (pend : c.q.status = 0)
    (l40 : Live c p s t 40) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (arg2 : t.regs.get? .x2 = some (c.frame))
    (arg11 : t.regs.get? .x11 = some (c.request))
    (arg13 : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (arg15 : t.regs.get? .x15 = some (word c.q.peer))
    (arg16 : t.regs.get? .x16 = some (packed c.q)) :
    ∃ u, Segment c.base c.caller t (pendingPath c) u ∧
      Live c p s u (if member c.q ≠ 0#64 then 54 else 42) ∧
      Ready s u ∧ u.mem = (spills c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (seenAddr c.state c.q) ∧
      u.regs.get? .x15 = some (word c.q.peer) ∧
      u.regs.get? .x16 = some (packed c.q) := by
  let m40 := t
  have ptr40 : m40.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ok40 : c.readable (c.request+16) 8 := ⟨rfl,.inr (.inl ⟨16,by decide,rfl⟩)⟩
  have read40 : loadWord p m40 (c.request+16) = member c.q := by
    exact (requestAt e ((spillChange e).widen (fun _ h => .inl h) |>.same mem) 16 (by decide)).trans (e.inputs.present pend)
  let m41 := advanceRegister c.base 40 m40 .x17 (member c.q)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=(c.request)) (a:=c.request+16) (word:=member c.q) e
    (.Regidx 11) (.Regidx 17) 16 .x17 id rfl ok40 (alignRead e ok40) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put17 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.request+16,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr40]; rfl
  have bl : m41.regs.get? .x17 = some (member c.q) := by
    simp (disch := decide) only [m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  let m42 := go c.base 41 54 m41 (member c.q ≠ 0#64)
  obtain ⟨h41,l42⟩ := l41.choose (j:=54) (k:=42) e rfl (member c.q ≠ 0#64) (branch41 e l41 bl)
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have a41 : Ready s m41 := armed.advance _ _ _ _ rfl
  have a42 : Ready s m42 := a41.test _ _ _ _
  refine ⟨m42,r40 (r41 (.done _)),l42,a42,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]

theorem hasSpace (e : Boundary c p s)
    (l42 : Live c p s t 42) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (arg2 : t.regs.get? .x2 = some (c.frame))
    (arg11 : t.regs.get? .x11 = some (c.request))
    (arg13 : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (arg15 : t.regs.get? .x15 = some (word c.q.peer))
    (arg16 : t.regs.get? .x16 = some (packed c.q)) :
    ∃ u, Segment c.base c.caller t (capacityPath c) u ∧
      Live c p s u (if 12 ≤ c.q.entries.length then 54 else 45) ∧
      Ready s u ∧ u.mem = (spills c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x13 = some (seenAddr c.state c.q) ∧
      u.regs.get? .x15 = some (word c.q.peer) ∧
      u.regs.get? .x16 = some (packed c.q) ∧
      u.regs.get? .x17 = some (count c.q) := by
  let m42 := t
  have ptr42 : m42.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ok42 : c.readable (c.request+8) 8 := ⟨rfl,.inr (.inl ⟨8,by decide,rfl⟩)⟩
  have read42 : loadWord p m42 (c.request+8) = count c.q := by
    exact (requestAt e ((spillChange e).widen (fun _ h => .inl h) |>.same mem) 8 (by decide)).trans e.inputs.count
  let m43 := advanceRegister c.base 42 m42 .x17 (count c.q)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=(c.request)) (a:=c.request+8) (word:=count c.q) e
    (.Regidx 11) (.Regidx 17) 8 .x17 id rfl ok42 (alignRead e ok42) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr42))
    read42 put17 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.request+8,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr42]; rfl
  have ex43 := Observed.RISCV64.execute_addi (prepared c.base 43 m43) _ (.Regidx 0) (.Regidx 14) 12 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 43 m43) = .ok 0#64 _ from rfl) (put14 _ _)
  let m44 := advanceRegister c.base 43 m43 .x14 (12#64)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x14 (12#64) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have bl : m44.regs.get? .x17 = some (count c.q) := by
    simp (disch := decide) only [m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have br : m44.regs.get? .x14 = some (12#64) := by
    simp (disch := decide) only [m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  let m45 := go c.base 44 54 m44 (12 ≤ (count c.q).toNat)
  obtain ⟨h44,l45⟩ := l44.choose (j:=54) (k:=45) e rfl (12 ≤ (count c.q).toNat) (branch44 e l44 bl br)
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have a43 : Ready s m43 := armed.advance _ _ _ _ rfl
  have a44 : Ready s m44 := a43.advance _ _ _ _ rfl
  have a45 : Ready s m45 := a44.test _ _ _ _
  change Live c p s m45 (if 12 ≤ (count c.q).toNat then 54 else 45) at l45
  rw [countFits e.valid] at l45
  refine ⟨m45,r42 (r43 (r44 (.done _))),l45,a45,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m45,m44,m43,m42,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg11,arg13,arg15,arg16,BitVec.add_zero]

end Libp2p.ScoreDuplicate.RISCV64
