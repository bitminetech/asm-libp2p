import Proofs.OnAcceptedRISCV64Action
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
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



def publishPath (c : Call) : List Observation := [event c.base 58,
  event c.base 59 (some (c.dest,8)),
  event c.base 60 (some (c.dest+8,8)),
  event c.base 61 (some (c.dest+16,8)),
  event c.base 62 (some (c.dest+24,8)),
  event c.base 63,
  event c.base 64 (some (c.actions+16,8)),
  event c.base 65]

theorem sendAdopt (e : Boundary c p s) (l : Live c p s t 58)
    (fit : 32 ≤ room c.q) (mem : t.mem = (configured c p s).mem)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (32#64))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x17 : t.regs.get? .x17 = some (c.q.token))
    (x13 : t.regs.get? .x13 = some (handle c.q)) :
    ∃ u, SegmentAt c t (publishPath c) u ∧ Live c p s u 68 ∧
      u.mem = (adopt (storeWord p) c.actions c.q (configured c p s)).mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m58 := t
  have l58 := l
  have ex58 := Observed.RISCV64.execute_addi (prepared c.base 58 m58) _ (.Regidx 0) (.Regidx 6) 2 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 58 m58) = .ok 0#64 _ from rfl) (put6 _ _)
  let m59 := advanceRegister c.base 58 m58 .x6 (2#64)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x6 (2#64) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have ptr59 : m59.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  have val59 : m59.regs.get? .x5 = some (32#64) := by
    simp (disch := decide) only [m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  let m60 := storeAdvanced p c.base 59 m59 (c.dest) (32#64)
  obtain ⟨h59,l60⟩ := l59.store (j:=60) (word:=32#64) (ptr:=c.dest) (a:=c.dest) e
    (.Regidx 5) (.Regidx 15) 0 rfl (startW e (by omega)) (alignWrite e (startW e (by omega))) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans ptr59))
    (reg5 _ _ ((prepare_read (by decide)).trans val59)) rfl
  have r59 : Recorded c (event c.base 59 (some (c.dest,8))) m59 m60 := by
    apply h59.recorded
    change event c.base 59 ((m59.regs.get? .x15).map (fun y => (y + (0#64),8))) = _
    rw [ptr59]; simp
  have ptr60 : m60.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  have val60 : m60.regs.get? .x6 = some (2#64) := by
    simp (disch := decide) only [m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  let m61 := storeAdvanced p c.base 60 m60 (c.dest+8) (2#64)
  obtain ⟨h60,l61⟩ := l60.store (j:=61) (word:=2#64) (ptr:=c.dest) (a:=c.dest+8) e
    (.Regidx 6) (.Regidx 15) 8 rfl (actionW e 8 (by decide) (by omega)) (alignWrite e (actionW e 8 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr60))
    (reg6 _ _ ((prepare_read (by decide)).trans val60)) rfl
  have r60 : Recorded c (event c.base 60 (some (c.dest+8,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x15).map (fun y => (y + (8#64),8))) = _
    rw [ptr60]; rfl
  have ptr61 : m61.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m61,m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  have val61 : m61.regs.get? .x17 = some (c.q.token) := by
    simp (disch := decide) only [m61,m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  let m62 := storeAdvanced p c.base 61 m61 (c.dest+16) (c.q.token)
  obtain ⟨h61,l62⟩ := l61.store (j:=62) (word:=c.q.token) (ptr:=c.dest) (a:=c.dest+16) e
    (.Regidx 17) (.Regidx 15) 16 rfl (actionW e 16 (by decide) (by omega)) (alignWrite e (actionW e 16 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr61))
    (reg17 _ _ ((prepare_read (by decide)).trans val61)) rfl
  have r61 : Recorded c (event c.base 61 (some (c.dest+16,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x15).map (fun y => (y + (16#64),8))) = _
    rw [ptr61]; rfl
  have ptr62 : m62.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  have val62 : m62.regs.get? .x13 = some (handle c.q) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  let m63 := storeAdvanced p c.base 62 m62 (c.dest+24) (handle c.q)
  obtain ⟨h62,l63⟩ := l62.store (j:=63) (word:=handle c.q) (ptr:=c.dest) (a:=c.dest+24) e
    (.Regidx 13) (.Regidx 15) 24 rfl (actionW e 24 (by decide) (by omega)) (alignWrite e (actionW e 24 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr62))
    (reg13 _ _ ((prepare_read (by decide)).trans val62)) rfl
  have r62 : Recorded c (event c.base 62 (some (c.dest+24,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x15).map (fun y => (y + (24#64),8))) = _
    rw [ptr62]; rfl
  have src63 : m63.regs.get? .x14 = some (word c.q.count) := by
    simp (disch := decide) only [m63,m62,m61,m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  have ex63 := Observed.RISCV64.execute_addi (prepared c.base 63 m63) _ (.Regidx 14) (.Regidx 14) 32 _
    (reg14 _ _ ((prepare_read (by decide)).trans src63)) (put14 _ _)
  let m64 := advanceRegister c.base 63 m63 .x14 (word c.q.count+32)
  obtain ⟨h63,l64⟩ := l63.writeReg (j:=64) e .x14 (word c.q.count+32) rfl (by decide) rfl ex63
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  have ptr64 : m64.regs.get? .x12 = some c.actions := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  have val64 : m64.regs.get? .x14 = some (word c.q.count+32) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]
  let m65 := storeAdvanced p c.base 64 m64 (c.actions+16) (word c.q.count+32)
  obtain ⟨h64,l65⟩ := l64.store (j:=65) (word:=word c.q.count+32) (ptr:=c.actions) (a:=c.actions+16) e
    (.Regidx 14) (.Regidx 12) 16 rfl (countW e) (alignWrite e (countW e)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr64))
    (reg14 _ _ ((prepare_read (by decide)).trans val64)) rfl
  have r64 : Recorded c (event c.base 64 (some (c.actions+16,8))) m64 m65 := by
    apply h64.recorded
    change event c.base 64 ((m64.regs.get? .x12).map (fun y => (y + (16#64),8))) = _
    rw [ptr64]; rfl
  let m66 := redirect c.base 65 68 m65
  obtain ⟨h65,l66⟩ := l65.taken (j:=68) e (jump65 e l65)
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  refine ⟨m66,r58 (r59 (r60 (r61 (r62 (r63 (r64 (r65 (.done _)))))))),l66,?_,?_⟩
  · exact (storeEq (storeEq (storeEq (storeEq (storeEq mem (c.dest) (32) p) (c.dest+8) (2) p) (c.dest+16) (c.q.token) p) (c.dest+24) (handle c.q) p) (c.actions+16) (word c.q.count+32) p)
  · simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,x13,BitVec.add_zero]

end Libp2p.OnAccepted.RISCV64
