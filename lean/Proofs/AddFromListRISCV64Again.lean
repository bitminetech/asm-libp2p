import Proofs.AddFromListRISCV64Control
import Proofs.AddFromListRISCV64Saved
noncomputable section
namespace Libp2p.AddFromList.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem again {a : Word} {xs : List Entry} {m : Machine} (e : Boundary c p s)
    (h : Ready c p s t 19 m) (st : Saved c p s m)
    (pos : loadWord p m (c.frame+24) = a+4) (count : loadWord p m (c.frame+32) = word xs.length) :
    ∃ u, Segment c.base c.caller t (resumeTrace c) u ∧ Ready c p s u 5 m ∧
      u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some (a+4) ∧
      u.regs.get? .x14 = some (word xs.length) := by
  obtain ⟨l19,sp,mem⟩ := h
  let m19 := t
  have ptr19 : m19.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m19,advance_other,advance_known,store_other,sp,redirected]
  have ok19 : c.readable (c.frame+24) 8 := .inl ⟨rfl,.inl (ok24 c)⟩
  have read19 : loadWord p m19 (c.frame+24) = a+4 := by
    have eq : m19.mem = m.mem := mem
    rw [sameRead p eq]; exact pos
  let m20 := advanceRegister c.base 19 m19 .x12 (a+4)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.frame) (a:=c.frame+24) (word:=a+4) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok19 (alignRead e ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr19))
    read19 put12 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+24,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr19]; rfl
  have ptr20 : m20.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m20,m19,advance_other,advance_known,store_other,sp,redirected]
  have ok20 : c.readable (c.frame+32) 8 := .inl ⟨rfl,.inl (ok32 c)⟩
  have read20 : loadWord p m20 (c.frame+32) = word xs.length := by
    have eq : m20.mem = m.mem := mem
    rw [sameRead p eq]; exact count
  let m21 := advanceRegister c.base 20 m20 .x14 (word xs.length)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.frame) (a:=c.frame+32) (word:=word xs.length) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok20 (alignRead e ok20) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr20))
    read20 put14 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.frame+32,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr20]; rfl
  have ptr21 : m21.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m21,m20,m19,advance_other,advance_known,store_other,sp,redirected]
  have ok21 : c.readable (c.frame+16) 8 := .inl ⟨rfl,.inl (ok16 c)⟩
  have read21 : loadWord p m21 (c.frame+16) = c.request := by
    have eq : m21.mem = m.mem := mem
    rw [sameRead p eq]; exact st.request
  let m22 := advanceRegister c.base 21 m21 .x11 (c.request)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok21 (alignRead e ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr21))
    read21 put11 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+16,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr21]; rfl
  let m23 := redirect c.base 22 5 m22
  obtain ⟨h22,l23⟩ := l22.taken (j:=5) e (branch22 e l22)
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  refine ⟨m23,r19 (r20 (r21 (r22 (.done _)))),⟨l23,?_,mem⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,sp,redirected]

end Libp2p.AddFromList.RISCV64
