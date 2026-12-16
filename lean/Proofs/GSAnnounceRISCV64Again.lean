import Proofs.GSAnnounceRISCV64Control
import Proofs.GSAnnounceRISCV64Saved
noncomputable section
namespace Libp2p.GSAnnounce.RISCV64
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
    (h : Ready c p s t 29 m) (st : Saved c p s m)
    (pos : loadWord p m (c.frame+24) = a+184) (count : loadWord p m (c.frame+32) = word xs.length) :
    ∃ u, Segment c.base c.caller t (resumeTrace c) u ∧ Ready c p s u 6 m ∧
      u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some (a+184) ∧
      u.regs.get? .x14 = some (word xs.length) := by
  obtain ⟨l29,sp,mem⟩ := h
  let m29 := t
  have ptr29 : m29.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m29,advance_other,advance_known,store_other,sp,redirected]
  have ok29 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (ok24 c)⟩
  have read29 : loadWord p m29 (c.frame+24) = a+184 := by
    have eq : m29.mem = m.mem := mem
    rw [sameRead p eq]; exact pos
  let m30 := advanceRegister c.base 29 m29 .x12 (a+184)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.frame) (a:=c.frame+24) (word:=a+184) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok29 (alignRead e ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr29))
    read29 put12 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+24,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr29]; rfl
  have ptr30 : m30.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m30,m29,advance_other,advance_known,store_other,sp,redirected]
  have ok30 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (ok32 c)⟩
  have read30 : loadWord p m30 (c.frame+32) = word xs.length := by
    have eq : m30.mem = m.mem := mem
    rw [sameRead p eq]; exact count
  let m31 := advanceRegister c.base 30 m30 .x14 (word xs.length)
  obtain ⟨h30,l31⟩ := l30.load (j:=31) (ptr:=c.frame) (a:=c.frame+32) (word:=word xs.length) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok30 (alignRead e ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr30))
    read30 put14 rfl (by decide) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+32,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr30]; rfl
  have ptr31 : m31.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m31,m30,m29,advance_other,advance_known,store_other,sp,redirected]
  have ok31 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (ok16 c)⟩
  have read31 : loadWord p m31 (c.frame+16) = c.request := by
    have eq : m31.mem = m.mem := mem
    rw [sameRead p eq]; exact st.request
  let m32 := advanceRegister c.base 31 m31 .x11 (c.request)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok31 (alignRead e ok31) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr31))
    read31 put11 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame+16,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr31]; rfl
  let m33 := redirect c.base 32 6 m32
  obtain ⟨h32,l33⟩ := l32.taken (j:=6) e (branch32 e l32)
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  refine ⟨m33,r29 (r30 (r31 (r32 (.done _)))),⟨l33,?_,mem⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m33,m32,m31,m30,m29,advance_other,advance_known,store_other,sp,redirected]

end Libp2p.GSAnnounce.RISCV64
