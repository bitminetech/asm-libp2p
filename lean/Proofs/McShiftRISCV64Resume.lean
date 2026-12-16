import Proofs.McShiftRISCV64Called
import Proofs.McDropTailRISCV64Equal
noncomputable section
namespace Libp2p.McShift.RISCV64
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

theorem prepSaved (e : Boundary c p s) (st : Saved c p s m) (x : Row) :
    Saved c p s (prepare (storeWord p) c.input c.q.cfg x m) := by
  have part {k : Nat} {a : Word} (bound : k+8 ≤ 40) (eq : a = c.input+word k) :
      ∀ i < 8, c.edits (address a i) := by
    intro i hi
    refine .inl ⟨⟨k + i,by omega⟩,?_⟩
    simp [eq,address,word,BitVec.ofNat_add,BitVec.add_assoc]
  have d0 : Delta p c.edits (spills c p s) m := st
  have w0 : c.writable (c.frame+24) := .inr (.inr (.inl rfl))
  have d1 := Delta.word e d0 w0 (part (k:=0) (by decide) (by rw [Call.input,BitVec.add_assoc]; rfl)) (x.heap.offset)
  have w1 : c.writable (c.frame+32) := .inr (.inr (.inr (.inl rfl)))
  have d2 := Delta.word e d1 w1 (part (k:=8) (by decide) (by rw [Call.input,BitVec.add_assoc]; rfl)) (word (2*c.q.cfg.capacity))
  have w2 : c.writable (c.frame+40) := .inr (.inr (.inr (.inr (.inl rfl))))
  have d3 := Delta.word e d2 w2 (part (k:=16) (by decide) (by rw [Call.input,BitVec.add_assoc]; rfl)) (word x.del.target.index)
  have w3 : c.writable (c.frame+48) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have d4 := Delta.word e d3 w3 (part (k:=24) (by decide) (by rw [Call.input,BitVec.add_assoc]; rfl)) (word c.q.cfg.stride)
  have w4 : c.writable (c.frame+56) := .inr (.inr (.inr (.inr (.inr (.inr (rfl))))))
  have d5 := Delta.word e d4 w4 (part (k:=32) (by decide) (by rw [Call.input,BitVec.add_assoc]; rfl)) (offset c.q.cfg x)
  simp [prepare,Call.input,BitVec.add_assoc]
  exact d5

theorem resume (e : Boundary c p s) (a : Arguments c p s t m x)
    (st : Saved c p s m) (inc : ∀ y, (c.inner x xs).owned y → c.edits y)
    (fin : McDropTail.RISCV64.Final (c.inner x xs) p t u)
    (foot : McDropTail.RISCV64.Footprint (c.inner x xs) p t u) :
    Ready c p s u 31 (after c p x xs m) ∧ Saved c p s (after c p x xs m) := by
  obtain ⟨stable,pc,_,sp,_,mem⟩ := fin
  have same : u.mem = (after c p x xs m).mem := by
    rw [mem]
    change (McDropTail.reference (dropRequest c.q.cfg x xs) (storeWord p) (IdxDel.RISCV64.storeCell p)
      c.state (free c p) id (save c p t)).mem = _
    unfold after evict
    rw [McDropTail.reference,McDropTail.reference,if_neg (by simp [dropRequest]),if_neg (by simp [dropRequest])]
    apply SeenDropTail.RISCV64.eraseEq
    unfold id McDropTail.retireRow
    apply storeEq
    apply storeEq
    apply McDropTail.RISCV64.heapEq
    exact storeEq (storeEq (storeEq a.mem _ _ p) _ _ p) _ _ p
  have done : Saved c p s u :=
    Delta.chain (Delta.same (prepSaved e st x) a.mem) foot inc
  have reg : Stable p t u :=
    ⟨fun r hr => stable.registers r (by cases r <;> first | rfl | contradiction),
      stable.tags,stable.effects,stable.cycles,stable.choices,stable.ordinary⟩
  exact ⟨⟨⟨a.stable.trans reg,keepImage e (full e done) (fun _ h => h),pc⟩,
    sp.trans a.sp,same⟩,Delta.same done same.symm⟩

theorem again (e : Boundary c p s) (h : Ready c p s t 31 m) :
    ∃ u, Segment c.base c.caller t [event c.base 31] u ∧ Ready c p s u 3 m := by
  obtain ⟨l,sp,mem⟩ := h
  obtain ⟨edge,live⟩ := l.taken (j:=3) e (branch31 e l)
  exact ⟨_,edge (.done _),live,(redirected _ _ _ _ _ (by decide) (by decide)).trans sp,mem⟩


end Libp2p.McShift.RISCV64
