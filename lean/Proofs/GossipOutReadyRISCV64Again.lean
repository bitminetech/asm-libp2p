import Proofs.GossipOutReadyRISCV64Control
import Proofs.GossipOutReadyRISCV64Saved
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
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
    (h : Ready c p s t 43 m) (st : Saved c p s m)
    (pos : loadWord p m (c.frame+24) = a+456) (count : loadWord p m (c.frame+32) = word xs.length) :
    ∃ u, Segment c.base c.caller t (resumeTrace c) u ∧ Ready c p s u 18 m ∧
      u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some (a+456) ∧
      u.regs.get? .x14 = some (word xs.length) := by
  obtain ⟨l43,sp,mem⟩ := h
  let m43 := t
  have ptr43 : m43.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m43,advance_other,advance_known,store_other,sp,redirected]
  have ok43 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (ok24 c)⟩
  have read43 : loadWord p m43 (c.frame+24) = a+456 := by
    have eq : m43.mem = m.mem := mem
    rw [sameRead p eq]; exact pos
  let m44 := advanceRegister c.base 43 m43 .x12 (a+456)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=c.frame) (a:=c.frame+24) (word:=a+456) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok43 (alignRead e ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr43))
    read43 put12 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+24,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr43]; rfl
  have ptr44 : m44.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m44,m43,advance_other,advance_known,store_other,sp,redirected]
  have ok44 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (ok32 c)⟩
  have read44 : loadWord p m44 (c.frame+32) = word xs.length := by
    have eq : m44.mem = m.mem := mem
    rw [sameRead p eq]; exact count
  let m45 := advanceRegister c.base 44 m44 .x14 (word xs.length)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (ptr:=c.frame) (a:=c.frame+32) (word:=word xs.length) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok44 (alignRead e ok44) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr44))
    read44 put14 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (c.frame+32,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr44]; rfl
  have ptr45 : m45.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m45,m44,m43,advance_other,advance_known,store_other,sp,redirected]
  have ok45 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (ok16 c)⟩
  have read45 : loadWord p m45 (c.frame+16) = c.request := by
    have eq : m45.mem = m.mem := mem
    rw [sameRead p eq]; exact st.request
  let m46 := advanceRegister c.base 45 m45 .x11 (c.request)
  obtain ⟨h45,l46⟩ := l45.load (j:=46) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok45 (alignRead e ok45) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr45))
    read45 put11 rfl (by decide) rfl
  have r45 : Recorded c (event c.base 45 (some (c.frame+16,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr45]; rfl
  let m33 := redirect c.base 46 18 m46
  obtain ⟨h46,l33⟩ := l46.taken (j:=18) e (branch46 e l46)
  have r46 : Recorded c (event c.base 46) m46 m33 := h46.recorded rfl
  refine ⟨m33,r43 (r44 (r45 (r46 (.done _)))),⟨l33,?_,mem⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m33,m46,m45,m44,m43,advance_other,advance_known,store_other,sp,redirected]

end Libp2p.GossipOutReady.RISCV64
