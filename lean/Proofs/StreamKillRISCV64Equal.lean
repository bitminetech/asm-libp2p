import Proofs.StreamKillRISCV64Closed
import Proofs.StreamKillRISCV64Hidden
import Proofs.StreamKillRISCV64Short
import Proofs.StreamKillRISCV64Reset
import Proofs.StreamKillRISCV64Other
import Proofs.StreamKillRISCV64Remote
import Proofs.StreamKillRISCV64Protocol
import Proofs.StreamKillRISCV64Full
import Proofs.StreamKillRISCV64Failed
import Proofs.StreamKillRISCV64Conclude
noncomputable section
namespace Libp2p.StreamKill.RISCV64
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

theorem prepareRelease (e : Boundary c p s) (d : Args c p s t) :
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
  by_cases closed : flags c.q &&& 80 = 80
  · exact stepClosed e d a f closed
  by_cases r : room c.q < 24
  · exact stepShort e d a f closed r
  · exact stepReset e d a f closed r

theorem releaseMemory (m : t.mem = (pending c p s).mem) :
    (StreamFree.RISCV64.result c.inner p t).mem = (result c p s).mem := by
  have before : (StreamFree.RISCV64.spills c.inner p t).mem =
      (StreamFree.RISCV64.spills c.inner p (pending c p s)).mem :=
    storeEq (storeEq (storeEq m _ _ p) _ _ p) _ _ p
  have tail := StreamFree.RISCV64.sameReset c.inner p before
  have rpc := HeapFree.RISCV64.sameWrites p c.state tail (HeapFree.reference c.q.free.rpc)
  have both := HeapFree.RISCV64.sameWrites p c.state rpc (HeapFree.reference c.q.free.proposals)
  unfold result StreamFree.RISCV64.result StreamFree.reference StreamFree.leave StreamFree.detach
    StreamFree.unlink StreamFree.retire
  split <;> split <;> repeat apply storeEq
  all_goals exact both

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t ∧ Safe c := by

  obtain ⟨v,init,args⟩ := start e
  obtain ⟨w,body,d⟩ := prepareRelease e args
  obtain ⟨u,sub,st,pc,sp,_,zero,out,foot⟩ := StreamFree.RISCV64.verified d.boundary
  have stable := d.stable.trans (show Stable p w u from
    ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩)
  have delta : Delta p c.edits (spills c p s) u :=
    d.changes.chain (show Delta p c.inner.owned w u from foot) (fun _ h => .inr h)
  have all : Delta p c.owned s u :=
    ((spillChange e).widen (fun _ h => Or.inl h)).chain delta (fun _ h => .inr h)
  have live : Live c p s u 41 := ⟨stable,keepImage e all (fun _ h => h),pc⟩
  have inside : ∀ a, SeenFind.AtByte c.frame 8 a → c.localMem.Contains a := by
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact region_contains_offset _ e.frameValid _ (show i < 16 by omega)
  have link : loadWord p u c.frame = c.caller := by
    rw [delta.read e (fun _ h => .inr h) (fun x h => .inl (inside x h))
      (fun x h => e.reserved x (inside x h))]
    exact latest e s (.inl rfl) _
  obtain ⟨t,last,abi,ret,stack,ra,status,mem⟩ := pop e live sp zero link
  exact ⟨t,⟨v,w,u,init,body,sub,last⟩,abi,ret,stack,ra,status,
    mem.trans (out.trans (releaseMemory d.mem)),all.same mem,initialSafe c,suffixSafe c,
    StreamFree.RISCV64.safe d.boundary sub,epilogueSafe c⟩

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
    exact ⟨_,run,foot,hs,StreamFree.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamFree.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩



end Libp2p.StreamKill.RISCV64
