import Proofs.SeenDropTailRISCV64Enter
import Proofs.SeenDropTailRISCV64Unique
noncomputable section
namespace Libp2p.SeenDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem unique (h : Run c s t) (g : Run c s u) : t = u := by
  unfold Run at h g
  split at h
  · rename_i emp
    rw [if_pos emp] at g
    exact segment_unique h g rfl
  · rename_i nz
    rw [if_neg nz] at g
    obtain ⟨a,first,last⟩ := h
    obtain ⟨b,first',last'⟩ := g
    cases segment_unique first first' rfl
    exact IdxDel.RISCV64.unique last last'

theorem bound (e : Boundary c p s) : (events c).length ≤ 5 + 1000*c.q.del.slots := by
  by_cases h : c.q.used = 0
  · simp [events,prologue,h] <;> omega
  have bd := IdxDel.RISCV64.bound (e.inner h)
  change (IdxDel.RISCV64.events c.inner).length ≤ 1000*c.q.del.slots at bd
  simp only [events,prologue,if_neg h,List.length_append,List.length_cons,List.length_nil]
  omega

theorem safe (e : Boundary c p s) : Safe c := by
  intro o ho a n data
  rw [events,List.mem_append] at ho
  rcases ho with front | body
  · left
    unfold prologue at front
    split at front <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at front <;>
      rcases front with rfl|rfl|rfl|rfl <;> simp [event] at data
    all_goals exact ⟨data.1.symm,data.2.symm⟩
  · split at body
    · contradiction
    · rename_i nz
      exact Or.inr (IdxDel.RISCV64.safe (e.inner nz) o body a n data)

theorem tracePublic : PublicTraceClaim := by
  intro c p s t l r
  obtain ⟨a,x,⟨_,_,vx,_⟩,_⟩ := verified l
  obtain ⟨b,y,⟨_,_,vy,_⟩,_⟩ := verified r
  refine ⟨_,_,x,y,?_⟩
  intro u v g h
  rw [unique g x,unique h y,vx,vy]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,ft⟩ := verified e
    exact ⟨t,run,ft,safe e⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨st,pc,_,eq⟩,_⟩ := verified e
    exact ⟨t,run,st,pc,st.registers .x2 rfl,(st.registers .x1 rfl).trans e.returnPtr,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,IdxDel.RISCV64.equal.timing.1,tracePublic⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,⟨st,pc,val,eq⟩,_⟩ := verified e
  · refine ⟨t,run,val,?_,eq⟩
    intro absent
    rw [eq,result,reference,if_pos absent]
  · exact ⟨t,run,st,pc,st.registers .x2 rfl,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.SeenDropTail.RISCV64
