import Proofs.StreamResetRISCV64Exit
import Proofs.StreamResetRISCV64Call
import Proofs.StreamResetRISCV64Unique
noncomputable section
namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 460000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem sameResult (c : Call) (p : Mapping) (xs : List Node) (eq : t.mem = u.mem) :
    (reference (storeWord p) (marshal c p) c.state c.q xs t).mem =
    (reference (storeWord p) (marshal c p) c.state c.q xs u).mem := by
  induction xs generalizing t u with
  | nil => exact finishCongr p c.state c.q eq
  | cons n xs ih =>
    rw [reference,reference]
    apply ih
    unfold release HeapFree.expected
    apply HeapFree.RISCV64.sameWrites p c.state
    cases t; cases u; dsimp at eq; subst_vars; rfl

theorem loop (e : Boundary c p s) {xs : List Node} (d : ReadyAt c p s t xs) :
    ∃ v, Loop c p xs t v ∧ Stable p s v ∧ v.regs.get? .PC = some c.caller ∧
      v.regs.get? .x2 = some c.stack ∧ v.regs.get? .x1 = some c.caller ∧
      v.regs.get? .x10 = some 0#64 ∧
      v.mem = (reference (storeWord p) (marshal c p) c.state c.q xs t).mem ∧ Footprint c p s v := by
  induction xs generalizing t with
  | nil =>
    exact exitLoop e d
  | cons n xs ih =>
    obtain ⟨x,first,a,savedEq⟩ := enter e d
    have bd := boundary e d a savedEq
    obtain ⟨y,heap,st,pc,sp,_,_,mem⟩ := HeapFree.RISCV64.verified bd
    obtain ⟨l,lr,ptr,stored,m,foot,ah⟩ := resumeEntry e d a savedEq st pc mem
    obtain ⟨w,last,ready,eq⟩ := back e l sp ptr stored lr foot ah
    obtain ⟨v,rest,st',pc',sp',ra',status,out,frame⟩ := ih ready
    refine ⟨v,?_,st',pc',sp',ra',status,?_,frame⟩
    · rw [Loop]
      exact ⟨x,y,w,first,bd,heap,last,rest⟩
    rw [reference,out]
    exact sameResult c p xs (eq.trans m)

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t := by
  obtain ⟨x,first,d,eq⟩ := setup e
  obtain ⟨v,rest,st,pc,sp,ra,status,out,frame⟩ := loop e d
  exact ⟨v,⟨x,first,rest⟩,st,pc,sp,ra,status,out.trans (sameResult c p c.q.nodes eq),frame⟩

theorem visitsBound {xs : List Node} (run : Loop c p xs s t) :
    (visits c xs).length ≤ 13 + 942*xs.length ∧ ∀ h ∈ xs, HeapFree.RISCV64.Safe (c.child h) := by
  induction xs generalizing s with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons h xs ih =>
    rw [Loop] at run
    obtain ⟨x,_,w,_,bd,_,_,tail⟩ := run
    have sub := ih tail
    have lim := HeapFree.RISCV64.bound bd
    constructor
    · simp only [visits,List.length_append,List.length_cons,show (before c h).length = 9 from rfl,
        show (resume c).length = 3 from rfl]
      omega
    intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · exact HeapFree.RISCV64.safe bd
    exact sub.2 n hn

theorem bound (run : Run c p s t) : (events c).length ≤ 19 + 942*c.q.nodes.length := by
  obtain ⟨_,_,tail⟩ := run
  have lim := (visitsBound tail).1
  simp only [events,List.length_append,show (entry c).length = 6 from rfl]
  omega

theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  obtain ⟨_,_,tail⟩ := run
  have keptOK : c.writable (c.record+88) := fieldWrite e 88 rfl (by decide)
  have readA : c.readable c.input 8 := ⟨rfl,.inl rfl⟩
  have readF : c.readable c.frame 8 := ⟨rfl,.inr (.inl rfl)⟩
  have readS : c.readable c.slot 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have readP : c.readable (c.frame+8) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have readR : c.readable (c.frame+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  constructor
  · intro o ho a n h
    simp [entry,exitPath] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
    all_goals obtain ⟨rfl,rfl⟩ := h
    all_goals first | exact readA | exact readF | exact readP | exact readR | exact ⟨rfl,.inr keptOK⟩ |
      exact ⟨rfl,.inr (fieldWrite e 96 rfl (by decide))⟩ | exact ⟨rfl,.inr (fieldWrite e 104 rfl (by decide))⟩ |
      exact ⟨rfl,.inr (fieldWrite e 24 rfl (by decide))⟩
  intro k hk
  refine ⟨?_,(visitsBound tail).2 _ hk⟩
  have z := e.valid.members k hk
  have next : c.writable (c.state+k.offset) := by rw [z.address]; exact stateWrite z.next
  intro o ho a n h
  simp [before,resume] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
  all_goals obtain ⟨rfl,rfl⟩ := h
  all_goals first | exact readS | exact readP | exact readR | exact ⟨rfl,.inr keptOK⟩ | exact ⟨rfl,.inr next⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p s t es et
  obtain ⟨a,left,_,_,_,_,sx,_⟩ := verified es
  obtain ⟨b,right,_,_,_,_,tx,_⟩ := verified et
  refine ⟨a,b,left,right,?_⟩
  intro u v hu hv
  rw [unique hu left,unique hv right,sx,tx]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,safe e run⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound run,fun n hn => HeapFree.writeBound (e.valid.members n hn).valid,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩

end Libp2p.StreamReset.RISCV64
