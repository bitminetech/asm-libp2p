import Proofs.MuxEndFrameRISCV64Dead
import Proofs.MuxEndFrameRISCV64Plain
import Proofs.MuxEndFrameRISCV64Fin
import Proofs.MuxEndFrameRISCV64Reset
import Proofs.MuxEndFrameRISCV64Conclude
noncomputable section
namespace Libp2p.MuxEndFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 420000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem prepareRelease (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (route c) u ∧
      (if matched c.q then Called c p s u else if finish c.q then Sent c p s u else Miss c p s u) := by
  by_cases live : c.q.live = 0#64
  · simp only [if_neg (show ¬matched c.q from fun h => h.1 live),if_neg (show ¬finish c.q from fun h => h.1 live)]
    exact stepDead e live
  by_cases rst : c.q.flags &&& 8#64 = 0#64
  · simp only [if_neg (show ¬matched c.q from fun h => h.2 rst)]
    by_cases fin : c.q.flags &&& 4#64 = 0#64
    · simp only [if_neg (show ¬finish c.q from fun h => h.2.2 fin)]
      exact stepPlain e live rst fin
    simp only [if_pos (show finish c.q from ⟨live,rst,fin⟩)]
    exact stepFin e live rst fin
  simp only [if_pos (show matched c.q from ⟨live,rst⟩)]
  exact stepReset e live rst

theorem releaseMemory (hit : matched c.q) (m : t.mem = (pending c p s).mem) :
    (StreamKill.RISCV64.result c.inner p t).mem = (result c p s).mem := by
  rw [result,if_pos hit]
  apply StreamKill.RISCV64.releaseMemory (s:=pending c p s)
    (t:=StreamKill.RISCV64.pending c.inner p t)
  unfold StreamKill.RISCV64.pending StreamKill.emit
  cases StreamKill.delivery c.inner.q <;> simp only [StreamKill.record]
  all_goals repeat apply storeEq
  all_goals exact m


theorem finMemory (hit : ¬matched c.q) (hf : finish c.q) (m : t.mem = (pending c p s).mem) :
    (StreamRemoteFin.RISCV64.result c.remote p t).mem = (result c p s).mem := by
  rw [result,if_neg hit,if_pos hf]
  unfold StreamRemoteFin.RISCV64.result StreamRemoteFin.reference
  repeat' split
  all_goals try simp only [StreamRemoteFin.appendEOF]
  all_goals repeat apply StreamRemoteFin.RISCV64.storeEq
  all_goals exact m

theorem saved (e : Boundary c p s) (delta : Delta p c.edits (spills c p s) u) :
    loadWord p u c.frame = c.caller := by
  have inside : ∀ a, SeenFind.AtByte c.frame 8 a → c.localMem.Contains a := by
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact region_contains_offset _ e.frameValid _ (show i < 16 by omega)
  rw [delta.read e (fun _ h => .inr h) (fun x h => .inl (inside x h))
    (fun x h => e.reserved x (inside x h))]
  exact latest e s (.inl rfl) _

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t ∧ Safe c := by

  obtain ⟨w,body,d⟩ := prepareRelease e
  by_cases hit : matched c.q
  case neg =>
    rw [if_neg hit] at d

    by_cases hf : finish c.q
    case pos =>
      rw [if_pos hf] at d
      obtain ⟨u,sub,st,pc,_,out⟩ := StreamRemoteFin.RISCV64.verified d.boundary
      obtain ⟨v,run,foot,safe⟩ := StreamRemoteFin.RISCV64.equal.memorySafety c.remote p w d.boundary
      cases StreamRemoteFin.RISCV64.segment_unique sub run rfl
      have stable := d.stable.trans (show Stable p w u from
        ⟨fun r hr => st.registers r (by cases r <;> first | rfl | contradiction),
          st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩)
      have sp := (st.registers .x2 rfl).trans d.boundary.stackPtr
      have delta : Delta p c.edits (spills c p s) u :=
        d.changes.chain (show Delta p c.remote.owned w u from foot) (fun _ h => .inr (.inr ⟨hf,h⟩))
      have all : Delta p c.owned s u :=
        ((spillChange e).widen (fun _ h => Or.inl h)).chain delta (fun _ h => .inr h)
      have live : Live c p s u 19 := ⟨stable,keepImage e all (fun _ h => h),pc⟩
      obtain ⟨t,last,abi,ret,stack,ra,status,mem⟩ := afterFin e hf live sp (saved e delta)
      exact ⟨t,⟨w,u,body,by rw [if_neg hit,if_pos hf]; exact ⟨d.boundary,sub⟩,last⟩,abi,ret,stack,ra,status,
        mem.trans (out.trans (finMemory hit hf d.mem)),all.same mem,routeSafe c,
        fun h => (hit h).elim,fun _ => safe,returnSafe c⟩
    rw [if_neg hf] at d
    have delta := (detached e).same d.mem
    obtain ⟨t,last,abi,ret,stack,ra,status,mem⟩ := restore e d.live d.sp (saved e delta)
    refine ⟨t,⟨w,w,body,by rw [if_neg hit,if_neg hf],by simpa [resume,hf] using last⟩,abi,ret,stack,ra,status,?_,?_,
        routeSafe c,fun h => (hit h).elim,fun h => (hf h).elim,returnSafe c⟩
    · rw [result,if_neg hit,if_neg hf]; exact mem.trans d.mem
    · have all : Delta p c.owned s w :=
        ((spillChange e).widen (fun _ h => Or.inl h)).chain delta (fun _ h => .inr h)
      exact all.same mem
  have nf : ¬finish c.q := fun h => hit.2 h.2.1
  rw [if_pos hit] at d
  obtain ⟨u,sub,st,pc,sp,_,_,out,foot,safe⟩ := StreamKill.RISCV64.verified d.boundary
  have stable := d.stable.trans (show Stable p w u from
    ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩)
  have delta : Delta p c.edits (spills c p s) u :=
    d.changes.chain (show Delta p c.inner.owned w u from foot) (fun _ h => .inr (.inl ⟨hit,h⟩))
  have all : Delta p c.owned s u :=
    ((spillChange e).widen (fun _ h => Or.inl h)).chain delta (fun _ h => .inr h)
  have live : Live c p s u 21 := ⟨stable,keepImage e all (fun _ h => h),pc⟩
  have link := saved e delta
  obtain ⟨t,last,abi,ret,stack,ra,status,mem⟩ := restore e live sp link
  exact ⟨t,⟨w,u,body,by rw [if_pos hit]; exact ⟨d.boundary,sub⟩,by simpa [resume,nf] using last⟩,abi,ret,stack,ra,status,
    mem.trans (out.trans (releaseMemory hit d.mem)),all.same mem,routeSafe c,
    fun _ => safe,fun h => (nf h).elim,returnSafe c⟩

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
    exact ⟨_,run,foot,hs,StreamKill.RISCV64.equal,StreamRemoteFin.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamKill.RISCV64.equal.timing,StreamRemoteFin.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩



end Libp2p.MuxEndFrame.RISCV64
