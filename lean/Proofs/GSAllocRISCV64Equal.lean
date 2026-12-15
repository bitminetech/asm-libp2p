import Proofs.GSAllocRISCV64Init
import Proofs.GSAllocRISCV64Start
import Proofs.GSAllocRISCV64Grow
import Proofs.GSAllocRISCV64Select
import Proofs.GSAllocRISCV64Large
import Proofs.GSAllocRISCV64Advance
import Proofs.GSAllocRISCV64Exhausted
import Proofs.GSAllocRISCV64Take
import Proofs.GSAllocRISCV64TakeNext
import Proofs.GSAllocRISCV64Split
import Proofs.GSAllocRISCV64Finish
noncomputable section
namespace Libp2p.GSAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



def Inv (c : Call) (p : Mapping) (s t : Machine) : Phase → Prop
  | .entry => t = s
  | .sizing k => Sizing c p s t k
  | .seeking j k => Seeking c p s t j k
  | .selected j k pos => Selected c p s t j k pos
  | .splitting j k pos => Splitting c p s t j k pos
  | .done => Done c p s t

theorem one (e : Boundary c p s) {a x d} (step : Legal c.q a x d) (h : Inv c p s t a) :
    ∃ u, Segment c.base c.caller t (record c x) u ∧ Inv c p s u d ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q x)).mem := by
  cases step with
  | start =>
    change t = s at h
    subst t
    exact runStart e
  | large => exact runLarge e h
  | grow lo hi no => exact runGrow e lo hi no h
  | ready lo hi yes => exact runSelect e lo hi yes h
  | advance lo le hi empty => exact runAdvance e lo le hi empty h
  | exhausted lo le empty => exact runExhausted e lo le empty h
  | @take j k pos lo le hi found =>
    cases next : c.q.next pos with
    | none => exact runTake e lo le hi found next h
    | some y => exact runTakeNext e lo le hi found next h
  | init block => exact runInit e block h
  | split lo le block => exact runSplit e lo le block h
  | finish block => exact runFinish e block h

theorem execute (e : Boundary c p s) {a xs} (path : Path c.q a xs) (h : Inv c p s t a) :
    ∃ u, Segment c.base c.caller t (xs.flatMap (record c)) u ∧ Done c p s u ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (xs.flatMap (edits c.q))).mem := by
  induction path generalizing t with
  | done => exact ⟨_,.done _,h,rfl⟩
  | @cons a d x xs step _ ih =>
    obtain ⟨_,g,w,m⟩ := one e step h
    obtain ⟨_,gs,ws,ms⟩ := ih w
    refine ⟨_,g.append gs,ws,?_⟩
    rw [ms,List.flatMap_cons]
    simp only [applyEdits,List.foldl_append]
    exact sameWrites p _ _ m (xs.flatMap (edits c.q))

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t 0 (result c p s) ∧ Footprint c p s t := by
  obtain ⟨_,g,⟨st,pc,status,foot⟩,mem⟩ := execute e (plan_path e.valid) (t:=s) rfl
  exact ⟨_,g,⟨st,pc,status,mem⟩,foot⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p s t es et
  obtain ⟨_,x,⟨_,_,vx,_⟩,_⟩ := verified es
  obtain ⟨_,y,⟨_,_,vy,_⟩,_⟩ := verified et
  refine ⟨_,_,x,y,?_⟩
  intro u v g h
  rw [segment_unique g x rfl,segment_unique h y rfl,vx,vy]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,foot⟩ := verified e
    exact ⟨t,run,foot,safe e.valid⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨st,pc,_,eq⟩,_⟩ := verified e
    exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,⟨st,pc,val,eq⟩,_⟩ := verified e
  · exact ⟨t,run,val,outcome e.valid,eq⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound e.valid,length_bound e.valid (plan_path e.valid),fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,val,eq⟩



end Libp2p.GSAlloc.RISCV64
