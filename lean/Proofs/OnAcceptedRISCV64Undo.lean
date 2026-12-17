import Proofs.ConnFreeRISCV64Equal
import Proofs.OnAcceptedRISCV64Row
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



theorem sameFree (a : ConnFree.RISCV64.Call) (p : Mapping) (eq : t.mem = u.mem) :
    (ConnFree.RISCV64.result a p t).mem = (ConnFree.RISCV64.result a p u).mem := by
  unfold ConnFree.RISCV64.result ConnFree.reference HeapFree.expected
  apply HeapFree.RISCV64.sameWrites
  apply VarintLength.RISCV64.patchWord_mem_congr
  unfold ConnFree.debit
  apply VarintLength.RISCV64.patchWord_mem_congr
  unfold ConnFree.clear ConnFree.RISCV64.zero32
  apply MuxRst.RISCV64.patchU32_mem_congr
  apply VarintLength.RISCV64.patchWord_mem_congr
  exact storeEq eq _ _ p

theorem freeWithin (e : Boundary c p s) (fail : drop c.q) (x : Address)
    (h : c.free.owned x) : c.rest x := by
  rcases h with g|g
  · change (Region.mk c.state c.q.release.heap.extent).Contains x at g
    rw [e.valid.extent fail] at g
    exact .inr (.inl g)
  · obtain ⟨i,hi,rfl⟩ := KeepOutbound.RISCV64.region_member_offset g
    change i < 16 at hi
    apply Or.inr; apply Or.inr; apply Or.inl
    have a := region_contains_offset _ e.extraValid (64 + i) (show 64 + i < 80 by omega)
    change c.extra.Contains (c.frame-16+word i)
    change c.extra.Contains (c.frame-80+word (64 + i)) at a
    rw [word,BitVec.ofNat_add,←BitVec.add_assoc,show c.frame-80+BitVec.ofNat 64 64 = c.frame-16 by bv_omega] at a
    exact a

theorem releaseSlot (e : Boundary c p s) (fail : drop c.q)
    (l : Live c p s t 66) (mem : t.mem = (configured c p s).mem)
    (h : Delta p c.rest (spills c p s) t)
    (x2 : t.regs.get? .x2 = some c.frame) (x10 : t.regs.get? .x10 = some c.state) :
    ∃ x u, SegmentAt c t (undoPath c) x ∧ Rollback c p x u ∧ Live c p s u 68 ∧
      u.mem = (ConnFree.RISCV64.result c.free p (configured c p s)).mem ∧
      Delta p c.rest (spills c p s) u ∧ u.regs.get? .x2 = some c.frame := by
  let m66 := t
  have l66 := l
  have src66 : m66.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,BitVec.add_zero]
  have ex66 := Observed.RISCV64.execute_addi (prepared c.base 66 m66) _ (.Regidx 2) (.Regidx 11) 56 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src66)) (put11 _ _)
  let m67 := advanceRegister c.base 66 m66 .x11 (c.frame+56)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x11 (c.frame+56) rfl (by decide) rfl ex66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl

  let x := enterFree c.base m67
  obtain ⟨h67,stable⟩ := transferFree e l67
  have r67 : Recorded c (event c.base 67) m67 x := h67.recorded rfl
  have a : ConnFree.RISCV64.Boundary c.free p x := by
    refine e.freeEntry fail x stable (read_put _ _ _) ?_ ?_ ?_ ?_ mem
    · rw [show x = enterFree c.base m67 from rfl,enterFree,read_put_other _ _ _ _ (by decide),read_put,linkFree]
    all_goals simp (disch := decide) only [x,m67,m66,enterFree_other,advance_known,advance_other,x2,x10]
  obtain ⟨u,run,st,pc,sp,_,_,done,foot⟩ := ConnFree.RISCV64.verified a
  have sd : Stable p x u := ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩
  have changes := (h.same (show x.mem = t.mem from rfl)).chain (Q:=c.free.owned) foot (freeWithin e fail)
  exact ⟨x,u,r66 (r67 (.done _)),by rw [Rollback,if_pos fail]; exact ⟨a,run⟩,
    ⟨stable.trans sd,keepImage e (ownedChange e changes) (fun _ v => v),pc⟩,
    done.trans (sameFree c.free p (show x.mem = (configured c p s).mem from mem)),changes,sp⟩

end Libp2p.OnAccepted.RISCV64
