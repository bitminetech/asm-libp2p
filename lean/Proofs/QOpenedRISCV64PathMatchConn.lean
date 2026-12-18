import Proofs.QOpenedRISCV64Ranges
noncomputable section
namespace Libp2p.QOpened.RISCV64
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


theorem stepMatchConn (e : Boundary c p s) (nz : localSlot c.q ≠ 0) (val : loadWord p h (c.state+ownerOffset c.q+1664) = c.q.transport) (l31 : Live c p s t 31) (mem : t.mem = h.mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k14 : t.regs.get? .x14 = some (c.state+ownerOffset c.q)) :
    ∃ u, Segment c.base c.caller t (matchConnPath c) u ∧ Live c p s u (if c.q.transport ≠ c.q.connection then 65 else 35) ∧
      u.mem = h.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) := by
  let m31 := t
  have ptr31 : m31.regs.get? .x14 = some (c.state+ownerOffset c.q) := by
    simp (disch := decide) only [m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ok31 : c.readable (c.state+ownerOffset c.q+1664) 8 := ⟨rfl,.inl (dataWrite31 e nz)⟩
  have read31 : loadWord p m31 (c.state+ownerOffset c.q+1664) = c.q.transport := by
    rw [sameRead p (show m31.mem = (h).mem from mem)]
    exact val
  let m32 := advanceRegister c.base 31 m31 .x15 (c.q.transport)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.state+ownerOffset c.q) (a:=c.state+ownerOffset c.q+1664) (word:=c.q.transport) e
    (.Regidx 14) (.Regidx 15) 1664 .x15 id rfl ok31 (alignRead e ok31) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr31))
    read31 put15 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.state+ownerOffset c.q+1664,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x14).map (fun y => (y + (1664#64),8))) = _
    rw [ptr31]; rfl
  have ptr32 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ok32 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  have read32 : loadWord p m32 (c.frame+24) = c.request := by
    exact keep24 e (t:=m32) (st.same rfl)
  let m33 := advanceRegister c.base 32 m32 .x11 (c.request)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok32 (alignRead e ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr32))
    read32 put11 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+24,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr32]; rfl
  have ptr33 : m33.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ok33 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read33 : loadWord p m33 (c.request+24) = c.q.connection := by
    exact (requestAt e (ownedChange e (t:=m33) (st.same rfl)) 24 (by decide)).trans e.inputs.connection
  let m34 := advanceRegister c.base 33 m33 .x16 (c.q.connection)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.request) (a:=c.request+24) (word:=c.q.connection) e
    (.Regidx 11) (.Regidx 16) 24 .x16 id rfl ok33 (alignRead e ok33) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr33))
    read33 put16 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.request+24,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr33]; rfl
  have bl : m34.regs.get? .x15 = some (c.q.transport) := by
    simp (disch := decide) only [m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have br : m34.regs.get? .x16 = some (c.q.connection) := by
    simp (disch := decide) only [m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  let m35 := go c.base 34 65 m34 (c.q.transport ≠ c.q.connection)
  obtain ⟨h34,l35⟩ := l34.choose (j:=65) (k:=35) e rfl (c.q.transport ≠ c.q.connection) (branch34 e l34 bl br)
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  refine ⟨m35,r31 (r32 (r33 (r34 (.done _)))),l35,(go_mem _ 34 65 m34 (c.q.transport ≠ c.q.connection)).trans mem,?_,?_⟩
  · simp (disch := decide) only [m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
