import Proofs.SeenDropTailRISCV64Enter
import Proofs.McPutRISCV64Enter
import Proofs.McPutRISCV64Post
import Proofs.McDropTailRISCV64Equal
import Proofs.IdxAddRISCV64Equal
noncomputable section
namespace Libp2p.McPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem widenDrop (st : McDropTail.RISCV64.Stable p s t) : Stable p s t :=
  ⟨fun r h => st.registers r (by cases r <;> first | rfl | contradiction),
   st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩

theorem widenIndex (st : IdxAdd.RISCV64.Stable p s t) : Stable p s t :=
  ⟨fun r h => st.registers r (by cases r <;> first | rfl | contradiction),
   st.tags,st.effects,st.cycles,st.choices,st.memory⟩

theorem sameDrop (c : Call) (p : Mapping) (f : full c.q) (m : t.mem = (spills c p s).mem) :
    (McDropTail.RISCV64.result c.drop p t).mem = (dropped c p s).mem := by
  rw [dropped,evict,if_pos f]
  change (McDropTail.RISCV64.result c.drop p t).mem =
    (McDropTail.RISCV64.result c.drop p (spills c p s)).mem
  generalize c.drop = d
  unfold McDropTail.RISCV64.result McDropTail.reference
  split
  · exact McDropTail.RISCV64.storeEq m
  · apply SeenDropTail.RISCV64.eraseEq
    unfold id McDropTail.retireRow
    apply McDropTail.RISCV64.storeEq
    apply McDropTail.RISCV64.storeEq
    apply McDropTail.RISCV64.heapEq
    unfold McDropTail.RISCV64.spill McDropTail.RISCV64.saved
    apply McDropTail.RISCV64.storeEq
    apply McDropTail.RISCV64.storeEq
    exact McDropTail.RISCV64.storeEq m

theorem removeOld (e : Boundary c p s) (l : Live c p s t (if full c.q then 7 else 9))
    (m : t.mem = (spills c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (a : t.regs.get? .x10 = some c.state) (b : t.regs.get? .x11 = some c.request) :
    ∃ u, Eviction c p t u ∧ Live c p s u 9 ∧ u.mem = (dropped c p s).mem ∧
      u.regs.get? .x2 = some c.frame := by
  by_cases f : full c.q
  · rw [if_pos f] at l
    obtain ⟨x,seg,st,args,mx⟩ := prepareDrop e l m sp a b
    have bd := e.dropEntry f x st args mx
    obtain ⟨u,run,h,pc,stack,_,mem⟩ := (show McDropTail.RISCV64.EffectsClaim from
      McDropTail.RISCV64.equal.effects) c.drop p x bd
    have mu := mem.trans (sameDrop c p f mx)
    have im := keepImage e (ownedChange e ((droppedPost e).delta.same mu)) (fun _ g => g)
    exact ⟨u,by rw [Eviction,if_pos f]; exact ⟨x,seg,bd,run⟩,
      ⟨st.trans (widenDrop h),im,pc⟩,mu,stack.trans args.2.2.1⟩
  · rw [if_neg f] at l
    exact ⟨t,by rw [Eviction,if_neg f],l,by rw [dropped,evict,if_neg f]; exact m,sp⟩

theorem insertUnique (bd : Insertion c p s) (a : InsertionRun c s t) (b : InsertionRun c s u) : t = u := by
  obtain ⟨w,_,_,det,_⟩ := (show IdxAdd.RISCV64.TerminationClaim from IdxAdd.RISCV64.equal.termination)
    _ _ _ _ _ _ _ _ bd
  exact (det _ _ a).1.trans (det _ _ b).1.symm

theorem insertNew (e : Boundary c p s) (l : Live c p s t 9) (m : t.mem = (dropped c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) :
    ∃ z v, SegmentAt c t (indexPath c) z ∧ Insertion c p z ∧ InsertionRun c z v ∧
      Live c p s v 15 ∧ v.mem = (indexed c p s).mem ∧ v.regs.get? .x2 = some c.frame := by
  obtain ⟨x,seg,st,args,mx⟩ := prepareInsert e l m ((droppedPost e).delta.same m) sp
  have bd := e.insertEntry x st args mx
  obtain ⟨v,run,h,mem⟩ := (show IdxAdd.RISCV64.EffectsClaim from IdxAdd.RISCV64.equal.effects)
    _ _ _ _ _ _ _ _ bd
  obtain ⟨u,r,pc,_⟩ := (show IdxAdd.RISCV64.ABIClaim from IdxAdd.RISCV64.equal.abi)
    _ _ _ _ _ _ _ _ bd
  cases insertUnique bd run r
  have mv : v.mem = (indexed c p s).mem :=
    mem.trans (IdxDel.RISCV64.storeEq mx _ _ p)
  have im := keepImage e (ownedChange e ((indexedPost e).delta.same mv)) (fun _ g => g)
  exact ⟨x,v,seg,bd,run,⟨st.trans (widenIndex h),im,pc⟩,mv,(h.registers .x2 rfl).trans args.2.2.1⟩

end Libp2p.McPut.RISCV64
