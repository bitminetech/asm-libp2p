import Proofs.OnStreamWriteRISCV64Bound
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

open scoped Classical in
theorem publicTrace : PublicTraceClaim := by
  intro c p s t bytes es d et len
  obtain ⟨a,left,_⟩ := verified es
  obtain ⟨b,right,_⟩ := verified et
  obtain ⟨x,_,front,entry,_,_,_,_,mx⟩ := lookup es
  obtain ⟨y,_,front',_,_,_,_,_,my⟩ := lookup et
  have eq : lookupTrace c p x = lookupTrace d p y := by
    have raw : AppStream.RISCV64.trace c.lookup p x = AppStream.RISCV64.trace c.lookup p y :=
      AppStream.RISCV64.publicTrace entry.1 ((probeHandle es mx).trans (probeHandle et my).symm)
        (fun i hi _ => (probeWords es mx i hi).trans (probeWords et my i hi).symm)
    unfold lookupTrace
    rw [raw]
    rfl
  have size : c.q.queue.count = d.q.queue.count := len
  have fit : Fits c.q ↔ Fits d.q := by unfold Fits; rw [size]
  have use : Active c.q ∧ Fits c.q ↔ Active d.q ∧ Fits d.q := and_congr Iff.rfl fit
  have reject : Reject c.q ↔ Reject d.q := by
    unfold Reject StreamQueue.Sufficient
    rw [fit,size]
    rfl
  refine ⟨a,b,x,y,left,right,front,front',?_⟩
  unfold events
  rw [eq]
  have last : (if Reject c.q then abortPath c ++ StreamAbort.RISCV64.events c.abort else []) =
      (if Reject d.q then abortPath d ++ StreamAbort.RISCV64.events d.abort else []) := by
    by_cases r : Reject c.q
    · rw [if_pos r,if_pos (reject.mp r)]; rfl
    · rw [if_neg r,if_neg (fun h => r (reject.mpr h))]
  rw [last]
  by_cases h : Active c.q ∧ Fits c.q
  · obtain ⟨m,em⟩ := queueEntry left h
    obtain ⟨n,en⟩ := queueEntry right (use.mp h)
    have tr : StreamQueue.RISCV64.events c.enqueue = StreamQueue.RISCV64.events d.enqueue :=
      (StreamQueue.RISCV64.tracePublic c.enqueue p m n bytes em en len).choose_spec.choose_spec.2.2
    rw [if_pos h,if_pos (use.mp h),tr]
    rfl
  rw [if_neg h,if_neg (fun g => h (use.mpr g))]
  rfl

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,safe run,AppStream.RISCV64.equal,StreamQueue.RISCV64.equal,StreamAbort.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,AppStream.RISCV64.equal.timing,
    StreamQueue.RISCV64.equal.timing,StreamAbort.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,(fun x _ => bound run x),fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩




end Libp2p.OnStreamWrite.RISCV64
