import Proofs.OnDialRISCV64Fields
noncomputable section
namespace Libp2p.OnDial.RISCV64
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



theorem pendingSafe (e : Boundary c p s) (nz : offset c.q ≠ 0)
    (h : Delta p c.rest (spills c p s) t) :
    Delta p c.rest (spills c p s) (pending (storeWord p) c.state c.q t) :=
  putRow e nz (putRow e nz h 8 (by decide) (by decide) 3073) 1672 (by decide) (by decide) c.q.socket

theorem markPending (e : Boundary c p s) (l : Live c p s t 57) (nz : offset c.q ≠ 0)
    (mem : t.mem = (configured c p s).mem) (h : Delta p c.rest (spills c p s) t)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (c.row))
    (x11 : t.regs.get? .x11 = some (c.request)) :
    ∃ u, SegmentAt c t (quicPath c) u ∧ Live c p s u 94 ∧
      u.mem = (pending (storeWord p) c.state c.q (configured c p s)).mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m57 := t
  have l57 := l

  have ex57 := ShellSize.RISCV64.execute_lui (prepared c.base 57 m57) (.Regidx 7) 1 _ (put7 _ _)
  let m58 := advanceRegister c.base 57 m57 .x7 (4096#64)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x7 (4096#64) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have ex58 := Observed.RISCV64.execute_addi (prepared c.base 58 m58) _ (.Regidx 7) (.Regidx 7) 3073 (4096#64)
    (reg7 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put7 _ _)
  let m59 := advanceRegister c.base 58 m58 .x7 (3073#64)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x7 (3073#64) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have ptr59 : m59.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x11,BitVec.add_zero]
  have val59 : m59.regs.get? .x7 = some (3073#64) := by
    simp (disch := decide) only [m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x11,BitVec.add_zero]
  let m60 := storeAdvanced p c.base 59 m59 (c.row+8) (3073#64)
  obtain ⟨h59,l60⟩ := l59.store (j:=60) (word:=3073#64) (ptr:=c.row) (a:=c.row+8) e
    (.Regidx 7) (.Regidx 5) 8 rfl (rowW e nz 8 (by decide) (by decide)) (alignWrite e (rowW e nz 8 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr59))
    (reg7 _ _ ((prepare_read (by decide)).trans val59)) rfl
  have r59 : Recorded c (event c.base 59 (some (c.row+8,8))) m59 m60 := by
    apply h59.recorded
    change event c.base 59 ((m59.regs.get? .x5).map (fun y => (y + (8#64),8))) = _
    rw [ptr59]; rfl

  have d59 : Delta p c.rest (spills c p s) m60 := putRow e nz h 8 (by decide) (by decide) 3073
  have ptr60 : m60.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x11,BitVec.add_zero]
  have ok60 : c.readable (c.request+120) 8 := ⟨rfl,.inr (.inr (.inl ⟨120,by decide,by decide,rfl⟩))⟩
  have read60 : loadWord p m60 (c.request+120) = c.q.socket := by
    exact (requestAt e (ownedChange e d59) 120 (by decide)).trans e.inputs.socket
  let m61 := advanceRegister c.base 60 m60 .x7 (c.q.socket)
  obtain ⟨h60,l61⟩ := l60.load (j:=61) (ptr:=(c.request)) (a:=c.request+120) (word:=c.q.socket) e
    (.Regidx 11) (.Regidx 7) 120 .x7 id rfl ok60 (alignRead e ok60) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr60))
    read60 put7 rfl (by decide) rfl
  have r60 : Recorded c (event c.base 60 (some (c.request+120,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x11).map (fun y => (y + (120#64),8))) = _
    rw [ptr60]; rfl
  have ptr61 : m61.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x11,BitVec.add_zero]
  have val61 : m61.regs.get? .x7 = some (c.q.socket) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x11,BitVec.add_zero]
  let m62 := storeAdvanced p c.base 61 m61 (c.row+1672) (c.q.socket)
  obtain ⟨h61,l62⟩ := l61.store (j:=62) (word:=c.q.socket) (ptr:=c.row) (a:=c.row+1672) e
    (.Regidx 7) (.Regidx 5) 1672 rfl (rowW e nz 1672 (by decide) (by decide)) (alignWrite e (rowW e nz 1672 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr61))
    (reg7 _ _ ((prepare_read (by decide)).trans val61)) rfl
  have r61 : Recorded c (event c.base 61 (some (c.row+1672,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x5).map (fun y => (y + (1672#64),8))) = _
    rw [ptr61]; rfl
  let m63 := redirect c.base 62 94 m62
  obtain ⟨h62,l63⟩ := l62.taken (j:=94) e (jump62 e l62)
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  refine ⟨m63,r57 (r58 (r59 (r60 (r61 (r62 (.done _)))))),l63,?_,?_⟩
  · exact storeEq (storeEq mem (c.row+8) 3073 p) (c.row+1672) c.q.socket p
  all_goals simp (disch := decide) only [m63,m62,m61,m60,m59,m58,m57,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x11,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
