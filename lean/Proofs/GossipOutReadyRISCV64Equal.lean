import Proofs.GossipOutReadyRISCV64Conclude
import Proofs.GossipOutReadyRISCV64Called
import Proofs.GossipOutReadyRISCV64Again
import Proofs.GossipOutReadyRISCV64Start
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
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


theorem execute (e : Boundary c p s) {a : Word} {xs : List Entry} {m : Machine}
    (h : Ready c p s t 18 m) (st : Saved c p s m) (key : t.regs.get? .x11 = some c.request)
    (pos : t.regs.get? .x12 = some a) (cnt : t.regs.get? .x14 = some (word xs.length))
    (data : RowsAt c p s a xs m) (list : Topics a xs)
    (members : ∀ x ∈ xs, x ∈ c.q.rows) (limit : xs.length ≤ 4096) (span : a.toNat + 456 * xs.length ≤ c.q.size) :
    ∃ u, Loop c p a xs t u ∧ Stable p s u ∧ u.regs.get? .PC = some c.caller ∧
      u.regs.get? .x2 = some c.stack ∧ u.regs.get? .x1 = some c.caller ∧
      u.regs.get? .x10 = some 0#64 ∧ u.mem = (finish c p a xs m).mem ∧
      Footprint c p s u ∧ LoopSafe c a xs := by
  induction xs generalizing t a m with
  | nil =>
    obtain ⟨u,run,abi,pc,sp,ra,z,mem⟩ := done e h st cnt
    exact ⟨u,run,abi,pc,sp,ra,z,mem,st.delta.same mem,epilogueSafe c⟩
  | cons x xs ih =>
    rw [RowsAt] at data
    rw [Topics] at list
    obtain ⟨used,flags,layout,tail⟩ := data
    have hx := members x (by simp)
    simp only [List.length_cons] at span
    obtain ⟨k,invokeRun,hk⟩ := called e h key pos cnt limit st hx list.1 (by omega) used flags
    obtain ⟨st0,cur0,num0⟩ := savedRow e st a x xs
    have nextStep : ∃ y, Deliver c p x k y ∧ Ready c p s y 43 (after c p a x xs m) ∧
        Saved c p s (after c p a x xs m) ∧ loadWord p (after c p a x xs m) (c.frame+24) = a+456 ∧
        loadWord p (after c p a x xs m) (c.frame+32) = word xs.length ∧
        (decision x ≠ 0 → GSSendSub.RISCV64.Safe (c.inner x)) := by
      by_cases skip : decision x = 0
      · rw [if_pos skip] at hk
        simp only [Deliver,after,if_pos skip]
        exact ⟨k,rfl,hk,st0,cur0,num0,fun h => False.elim (h skip)⟩
      rw [if_neg skip] at hk
      obtain ⟨i,dispatchRun,sa⟩ := deliver e hk st0
      have inner := layout skip i sa.stable sa.pc sa.link sa.sp sa.state sa.input sa.mem
      obtain ⟨y,send,post,nxt,row,len,safe⟩ := resumeRow e st hx skip sa inner
      refine ⟨y,?_,post,nxt,row,len,fun _ => safe⟩
      rw [Deliver,if_neg skip]
      exact ⟨i,dispatchRun,send⟩
    obtain ⟨y,body,post,next,cur,num,inner⟩ := nextStep
    obtain ⟨j,back,hw,req,ptr,len⟩ := again e post next cur num
    obtain ⟨u,rest,abi,pc,sp,ra,z,last,foot,safe⟩ :=
      ih hw next req ptr len tail list.2 (fun _ h => members _ (List.mem_cons_of_mem _ h))
        (by simp at limit; omega) (by bv_omega)
    exact ⟨u,⟨k,y,j,invokeRun,body,back,rest⟩,abi,pc,sp,ra,z,last,foot,
      invokeSafe c hx list.1,(fun nz => ⟨dispatchSafe c,inner nz⟩),resumeTraceSafe c,safe⟩

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t ∧ Safe c := by

  obtain ⟨v,init,h,state⟩ := start e
  obtain ⟨w,ad,post,saved,ext⟩ := extendPeer e h state
  obtain ⟨k,read,ready,req,ptr,len⟩ := enterLoop e post saved
  obtain ⟨u,run,st,pc,sp,ra,z,last,foot,safe⟩ :=
    execute e ready saved req ptr len e.rows e.valid.topics (fun _ h => h) e.valid.count e.valid.table.2.2.1
  exact ⟨u,⟨v,w,k,init,ad,read,run⟩,st,pc,sp,ra,z,last,foot,initialSafe c,
    fun nz => ⟨extensionTraceSafe c,ext nz⟩,enterSafe c,safe⟩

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
    exact ⟨_,run,foot,hs,GSSendExt.RISCV64.equal,GSSendSub.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,GSSendExt.RISCV64.equal.timing,GSSendSub.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound e.valid run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩



end Libp2p.GossipOutReady.RISCV64
