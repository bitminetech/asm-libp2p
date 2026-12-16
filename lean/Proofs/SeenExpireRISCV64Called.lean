import Proofs.SeenExpireRISCV64Transfer
import Proofs.SeenExpireRISCV64Read
import Proofs.SeenExpireRISCV64Start
noncomputable section
namespace Libp2p.SeenExpire.RISCV64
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



variable {m : Machine} {x : Row} {xs : List Row}

structure Arguments (c : Call) (p : Mapping) (s u m : Machine) (x : Row) : Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some (c.base+35600)
  link : u.regs.get? .x1 = some (c.base+112)
  sp : u.regs.get? .x2 = some c.frame
  params : Params c u
  mem : u.mem = (prepare (storeWord p) c.input x m).mem

theorem called (e : Boundary c p s) (h : Ready c p s t 26 m)
    (args : Params c t) (old : t.regs.get? .x15 = some (word x.del.target.index)) :
    ∃ u, Segment c.base c.caller t (invoke c) u ∧ Arguments c p s u m x := by
  obtain ⟨l26,sp,mem⟩ := h
  obtain ⟨i,k,tab,cnt⟩ := args
  have ok : c.writable (c.input+8) := .inr rfl
  let m27 := storeAdvanced p c.base 26 t (c.input+8) (word x.del.target.index)
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (word:=word x.del.target.index) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 15) (.Regidx 11) 8 rfl ok (alignWrite e ok) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k))
    (reg15 _ _ ((prepare_read (by decide)).trans old)) rfl
  have r26 : Recorded c (event c.base 26 (some (c.input+8,8))) t m27 := by
    apply h26.recorded
    change event c.base 26 ((t.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [k]; rfl
  obtain ⟨h27,stable⟩ := transferDrop e l27
  have r27 : Recorded c (event c.base 27) m27 (enterDrop c.base m27) := h27.recorded rfl
  refine ⟨_,r26 (r27 (.done _)),stable,read_put _ _ _,?_,?_,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [enterDrop,read_put_other _ _ _ _ (by decide),read_put,linkDrop]
  all_goals first | exact storeEq mem _ _ p | simp (disch := decide) only [enterDrop_other,m27,store_other,sp,i,k,tab,cnt]

theorem resume (e : Boundary c p s) (a : Arguments c p s t m x)
    (st : Saved c p s m) (valid : SeenDropTail.Valid (dropRequest c.q.cfg x xs))
    (fin : SeenDropTail.RISCV64.Final (c.inner x xs) p t u 0 (SeenDropTail.RISCV64.result (c.inner x xs) p t))
    (foot : SeenDropTail.RISCV64.Footprint (c.inner x xs) p t u) :
    Ready c p s u 28 (after c p x xs m) ∧ Saved c p s (after c p x xs m) := by
  obtain ⟨stable,pc,_,mem⟩ := fin
  have same : u.mem = (after c p x xs m).mem := by
    rw [mem]
    change (SeenDropTail.reference (dropRequest c.q.cfg x xs) (IdxDel.RISCV64.storeCell p)
      (storeWord p) c.state c.count t).mem = _
    unfold after evict
    rw [SeenDropTail.reference,SeenDropTail.reference,if_neg (by simp [dropRequest]),if_neg (by simp [dropRequest])]
    exact SeenDropTail.RISCV64.eraseEq p _ _ (storeEq a.mem _ _ p)
  have done : Saved c p s u := by
    have prep : Saved c p s t := by
      have z : Delta p c.edits (spills c p s) m := st
      exact (Delta.set e z (a:=c.input+8) (.inr rfl) (fun _ z => .inl z) (word x.del.target.index)).same a.mem
    refine Delta.chain prep (Q:=fun y => (c.inner x xs).owned y ∨ (c.inner x xs).inner.owned y) foot ?_
    intro y hy
    rcases hy with ⟨i,hi,eq⟩|cells
    · exact .inr (.inl ⟨⟨i,hi⟩,eq⟩)
    have slots : x.del.slots = 2*c.q.cfg.capacity := valid.slots
    change (⟨c.state,4*x.del.slots⟩ : Region).Contains y at cells
    rw [slots] at cells
    exact .inr (.inr cells)
  have reg : Stable p t u :=
    ⟨fun r hr => stable.registers r (by cases r <;> first | rfl | contradiction),
      stable.tags,stable.effects,stable.cycles,stable.choices,stable.ordinary⟩
  exact ⟨⟨⟨a.stable.trans reg,keepImage e (full e done) (fun _ h => h),pc⟩,
    (stable.registers .x2 rfl).trans a.sp,same⟩,Delta.same done same.symm⟩

theorem again (e : Boundary c p s) (h : Ready c p s t 28 m) :
    ∃ u, Segment c.base c.caller t [event c.base 28] u ∧ Ready c p s u 6 m := by
  obtain ⟨l,sp,mem⟩ := h
  obtain ⟨edge,live⟩ := l.taken (j:=6) e (branch28 e l)
  exact ⟨_,edge (.done _),live,(redirected _ _ _ _ _ (by decide) (by decide)).trans sp,mem⟩

end Libp2p.SeenExpire.RISCV64
