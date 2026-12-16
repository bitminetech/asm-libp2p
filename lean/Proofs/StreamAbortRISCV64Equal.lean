import Proofs.StreamAbortRISCV64Hidden
import Proofs.StreamAbortRISCV64Short
import Proofs.StreamAbortRISCV64Reset
import Proofs.StreamAbortRISCV64Other
import Proofs.StreamAbortRISCV64Remote
import Proofs.StreamAbortRISCV64Protocol
import Proofs.StreamAbortRISCV64Full
import Proofs.StreamAbortRISCV64Failed
import Proofs.StreamAbortRISCV64Conclude
noncomputable section
namespace Libp2p.StreamAbort.RISCV64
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

theorem prepareReset (e : Boundary c p s) (d : Args c p s t) :
    ∃ u, Segment c.base c.caller t (suffixPath c) u ∧ Called c p s u := by
  by_cases a : c.q.kind ≠ 3
  · by_cases b : c.q.kind ≠ 0
    · exact stepOther e d a b
    by_cases f : flags c.q &&& 1 = 0
    · exact stepRemote e d a b f
    by_cases h : c.q.target ≠ 3
    · exact stepProtocol e d a b f h
    by_cases r : room c.q < 32
    · exact stepFull e d a b f h r
    · exact stepFailed e d a b f h r
  by_cases f : flags c.q &&& 128 = 0
  · exact stepHidden e d a f
  by_cases r : room c.q < 24
  · exact stepShort e d a f r
  · exact stepReset e d a f r

theorem resetMemory (m : t.mem = (pending c p s).mem) :
    (StreamReset.RISCV64.result c.inner p t).mem = (result c p s).mem := by
  apply StreamReset.RISCV64.sameResult c.inner p c.inner.q.nodes
  unfold StreamReset.RISCV64.spills StreamReset.RISCV64.initialFrame
  exact storeEq (storeEq (storeEq m _ _ p) _ _ p) _ _ p

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t ∧ Safe c := by

  obtain ⟨v,init,args⟩ := start e
  obtain ⟨w,body,d⟩ := prepareReset e args
  obtain ⟨u,sub,st,pc,sp,_,zero,out,foot⟩ := StreamReset.RISCV64.verified d.boundary
  have stable := d.stable.trans (show Stable p w u from
    ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩)
  have delta : Delta p c.edits (spills c p s) u :=
    d.changes.chain (show Delta p c.inner.owned w u from foot) (fun _ h => .inr h)
  have all : Delta p c.owned s u :=
    ((spillChange e).widen (fun _ h => Or.inl h)).chain delta (fun _ h => .inr h)
  have live : Live c p s u 38 := ⟨stable,keepImage e all (fun _ h => h),pc⟩
  have inside : ∀ a, SeenFind.AtByte c.frame 8 a → c.localMem.Contains a := by
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact region_contains_offset _ e.frameValid _ (show i < 16 by omega)
  have link : loadWord p u c.frame = c.caller := by
    rw [delta.read e (fun _ h => .inr h) (fun x h => .inl (inside x h))
      (fun x h => e.reserved x (inside x h))]
    exact latest e s (.inl rfl) _
  obtain ⟨t,last,abi,ret,stack,ra,status,mem⟩ := pop e live sp zero link
  exact ⟨t,⟨v,w,u,init,body,sub,last⟩,abi,ret,stack,ra,status,
    mem.trans (out.trans (resetMemory d.mem)),all.same mem,initialSafe c,suffixSafe c,
    StreamReset.RISCV64.safe d.boundary sub,epilogueSafe c⟩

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
    exact ⟨_,run,foot,hs,StreamReset.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamReset.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩



end Libp2p.StreamAbort.RISCV64
