import Proofs.QuicStreamResetRISCV64Key
import Proofs.QuicStreamResetRISCV64Index
import Proofs.QuicStreamResetRISCV64Dead
import Proofs.QuicStreamResetRISCV64Stale
import Proofs.QuicStreamResetRISCV64Full
import Proofs.QuicStreamResetRISCV64Reset
import Proofs.QuicStreamResetRISCV64Conclude
noncomputable section
namespace Libp2p.QuicStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem prepareRelease (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (route c) u ∧
      (if matched c.q then Called c p s u else Miss c p s u) := by
  by_cases key : c.q.key < c.q.count
  · by_cases index : c.q.index < c.q.count
    · by_cases live : c.q.live = 0
      · simp only [if_neg (show ¬matched c.q from fun h => h.2.2.1 live)]
        exact stepDead e key index live
      by_cases id : c.q.id = c.q.event.stream
      · simp only [if_pos (show matched c.q from ⟨key,index,live,id⟩)]
        by_cases fit : space c.q < 56
        · exact stepFull e key index live id fit
        exact stepReset e key index live id fit
      simp only [if_neg (show ¬matched c.q from fun h => id h.2.2.2)]
      exact stepStale e key index live id
    simp only [if_neg (show ¬matched c.q from fun h => index h.2.1)]
    exact stepIndex e key index
  simp only [if_neg (show ¬matched c.q from fun h => key h.1)]
  exact stepKey e key

theorem releaseMemory (hit : matched c.q) (m : t.mem = (pending c p s).mem) :
    (StreamKill.RISCV64.result c.inner p t).mem = (result c p s).mem := by
  rw [result,if_pos hit]
  apply StreamKill.RISCV64.releaseMemory (s:=pending c p s)
    (t:=StreamKill.RISCV64.pending c.inner p t)
  unfold StreamKill.RISCV64.pending StreamKill.emit
  cases StreamKill.delivery c.inner.q <;> simp only [StreamKill.record]
  all_goals repeat apply storeEq
  all_goals exact m

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t ∧ Safe c := by

  obtain ⟨w,body,d⟩ := prepareRelease e
  by_cases hit : matched c.q
  case neg =>
    rw [if_neg hit] at d
    have link : loadWord p w c.frame = c.caller := by
      rw [sameRead p d.mem]
      exact latest e s (.inl rfl) _
    obtain ⟨t,last,abi,ret,stack,ra,status,mem⟩ := restore e d.live d.sp link
    refine ⟨t,⟨w,w,body,by rw [if_neg hit],last⟩,abi,ret,stack,ra,status,?_,?_,
        routeSafe c,fun h => (hit h).elim,epilogueSafe c⟩
    · rw [result,if_neg hit]; exact mem.trans d.mem
    · exact ((spillChange e).widen (fun _ h => Or.inl h)).same (mem.trans d.mem)
  rw [if_pos hit] at d
  obtain ⟨u,sub,st,pc,sp,_,_,out,foot,safe⟩ := StreamKill.RISCV64.verified d.boundary
  have stable := d.stable.trans (show Stable p w u from
    ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩)
  have delta : Delta p c.edits (spills c p s) u :=
    d.changes.chain (show Delta p c.inner.owned w u from foot) (fun _ h => .inr h)
  have all : Delta p c.owned s u :=
    ((spillChange e).widen (fun _ h => Or.inl h)).chain delta (fun _ h => .inr h)
  have live : Live c p s u 30 := ⟨stable,keepImage e all (fun _ h => h),pc⟩
  have inside : ∀ a, SeenFind.AtByte c.frame 8 a → c.localMem.Contains a := by
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact region_contains_offset _ e.frameValid _ (show i < 16 by omega)
  have link : loadWord p u c.frame = c.caller := by
    rw [delta.read e (fun _ h => .inr h) (fun x h => .inl (inside x h))
      (fun x h => e.reserved x (inside x h))]
    exact latest e s (.inl rfl) _
  obtain ⟨t,last,abi,ret,stack,ra,status,mem⟩ := restore e live sp link
  exact ⟨t,⟨w,u,body,by rw [if_pos hit]; exact ⟨d.boundary,sub⟩,last⟩,abi,ret,stack,ra,status,
    mem.trans (out.trans (releaseMemory hit d.mem)),all.same mem,routeSafe c,
    fun _ => safe,epilogueSafe c⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t es et
  obtain ⟨a,left,_,_,_,_,sx,_⟩ := verified es
  obtain ⟨b,right,_,_,_,_,tx,_⟩ := verified et
  refine ⟨a,b,left,right,?_⟩
  intro u v hu hv
  rw [unique hu left,unique hv right,sx,tx]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,foot,hs⟩ := verified e
    exact ⟨_,run,foot,hs,StreamKill.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamKill.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩



end Libp2p.QuicStreamReset.RISCV64
