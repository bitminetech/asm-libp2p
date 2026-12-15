import Proofs.OnConnectedRISCV64Shortbuffer
import Proofs.OnConnectedRISCV64Outside
import Proofs.OnConnectedRISCV64Stale
import Proofs.OnConnectedRISCV64Quic
import Proofs.OnConnectedRISCV64Begincopy
import Proofs.OnConnectedRISCV64Loop
import Proofs.OnConnectedRISCV64Finish
import Proofs.OnConnectedRISCV64Safe
noncomputable section
namespace Libp2p.OnConnected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t (status c.q) (result c p s) ∧ Footprint c p s t := by
  by_cases hi : inTable c.q
  case neg =>
    obtain ⟨v,first,h,mem⟩ := outside e hi
    obtain ⟨u,ret,out⟩ := success e h mem
    refine ⟨u,?_,?_,?_⟩
    · simpa [Run,events,finish,hi] using first.append ret
    · simpa [status,hit,result,reference,commit,hi] using out
    · intro a _
      rw [out.2.2.2]
  by_cases hd : dialing c.q
  case neg =>
    obtain ⟨v,first,h,mem⟩ := stale e hi hd
    obtain ⟨u,ret,out⟩ := success e h mem
    refine ⟨u,?_,?_,?_⟩
    · simpa [Run,events,finish,hi,hd] using first.append ret
    · simpa [status,hit,result,reference,commit,hi,hd] using out
    · intro a _
      rw [out.2.2.2]
  by_cases ht : tcp c.q
  case neg =>
    obtain ⟨v,first,h,mem⟩ := quic e hi hd ht
    obtain ⟨u,ret,out⟩ := success e h mem
    refine ⟨u,?_,?_,?_⟩
    · simpa [Run,events,finish,hi,hd,ht] using first.append ret
    · simpa [status,hit,result,reference,commit,hi,hd,ht] using out
    · intro a _
      rw [out.2.2.2]
  by_cases hf : fits c.q
  case neg =>
    obtain ⟨v,first,h,mem⟩ := shortBuffer e hi hd ht hf
    obtain ⟨u,ret,out⟩ := failure e h mem
    refine ⟨u,?_,?_,?_⟩
    · simpa [Run,events,finish,hi,hd,ht,hf] using first.append ret
    · simpa [status,hit,result,reference,commit,hi,hd,ht,hf] using out
    · intro a _
      rw [out.2.2.2]
  have f : commit c.q := ⟨⟨hi,hd,ht⟩,hf⟩
  obtain ⟨v,first,h⟩ := beginCopy e hi hd ht hf
  obtain ⟨w,loop,done⟩ := copyLoop e f h 28 rfl
  obtain ⟨u,ret,out⟩ := success e done.live done.mem
  refine ⟨u,?_,?_,done.diff.same out.2.2.2⟩
  · simpa [Run,events,hi,hd,ht,hf,prepare,finish] using ((first.append loop).append ret)
  · simp only [status,hf,not_true_eq_false,and_false,if_false,result,reference,if_pos f,length]
    exact out

theorem publicTrace : PublicTraceClaim := by
  intro c p s t l r
  obtain ⟨a,x,⟨_,_,vx,_⟩,_⟩ := verified l
  obtain ⟨b,y,⟨_,_,vy,_⟩,_⟩ := verified r
  refine ⟨_,_,x,y,?_⟩
  intro u v g h
  rw [segment_unique g x rfl,segment_unique h y rfl,vx,vy]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,foot⟩ := verified e
    exact ⟨t,run,foot,safe c⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨st,pc,_,eq⟩,_⟩ := verified e
    exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,⟨st,pc,val,eq⟩,_⟩ := verified e
  · exact ⟨t,run,val,outcome c.q,eq⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound c,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.OnConnected.RISCV64
