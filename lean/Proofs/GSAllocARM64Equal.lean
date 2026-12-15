import Proofs.GSAllocARM64Init
import Requirements.GSAllocARM64Equal
import Proofs.GSAllocARM64Start
import Proofs.GSAllocARM64Grow
import Proofs.GSAllocARM64Ready
import Proofs.GSAllocARM64Toolarge
import Proofs.GSAllocARM64Advance
import Proofs.GSAllocARM64Exhausted
import Proofs.GSAllocARM64Take
import Proofs.GSAllocARM64Split
import Proofs.GSAllocARM64Finish
import Proofs.GSAllocARM64TakeNext
import Proofs.GSAllocARM64Safe
namespace Libp2p.GSAlloc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 44000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


variable {k j pos : Nat}


def Inv (b : Word) (s t : State) (q : Request) : Phase → Prop
  | .entry => t = s
  | .sizing k => Sizing b s t q k
  | .seeking j k => Seeking b s t q j k
  | .selected j k pos => Selected b s t q j k pos
  | .splitting j k pos => Splitting b s t q j k pos
  | .done => Done s t q

theorem Sizing.memEq (h : Sizing b s t q k) : t.mem = s.mem := h.2.2
theorem Seeking.memEq (h : Seeking b s t q j k) : t.mem = s.mem := h.2.2

theorem one (e : CallBoundary b s q) {a x d} (step : Legal q a x d) (h : Inv b s t q a) :
    ∃ u, Segment b t (record b s q x) u ∧ Inv b s u q d ∧
      u.mem = applyEdits Memory.write64 (ptr s) (out s) t.mem (edits q x) := by
  cases step with
  | start =>
    change t = s at h
    subst t
    obtain ⟨_,g,w⟩ := runStart e
    exact ⟨_,g,w,w.2.2⟩
  | large => exact runToolarge e h
  | grow lo hi no =>
    obtain ⟨_,g,w⟩ := runGrow e lo hi no h
    exact ⟨_,g,w,w.2.2.trans (Sizing.memEq h).symm⟩
  | ready lo hi yes =>
    obtain ⟨_,g,w⟩ := runReady e lo hi yes h
    exact ⟨_,g,w,w.2.2.trans (Sizing.memEq h).symm⟩
  | advance lo le hi empty =>
    obtain ⟨_,g,w⟩ := runAdvance e lo le hi empty h
    exact ⟨_,g,w,w.2.2.trans (Seeking.memEq h).symm⟩
  | exhausted lo le empty => exact runExhausted e lo le empty h
  | @take j k pos lo le hi found =>
    cases next : q.next pos with
    | none => exact runTake e lo le hi found next h
    | some y => exact runTakeNext e lo le hi found next h
  | init block => exact runInit e block h
  | split lo le block => exact runSplit e lo le block h
  | finish block => exact runFinish e block h

theorem execute (e : CallBoundary b s q) {a xs} (path : Path q a xs) (h : Inv b s t q a) :
    ∃ u, Segment b t (xs.flatMap (record b s q)) u ∧ Done s u q ∧
      u.mem = applyEdits Memory.write64 (ptr s) (out s) t.mem (xs.flatMap (edits q)) := by
  induction path generalizing t with
  | done => exact ⟨_,.stop _,h,rfl⟩
  | cons step _ ih =>
    obtain ⟨_,g,w,m⟩ := one e step h
    obtain ⟨_,gs,ws,ms⟩ := ih w
    refine ⟨_,g.append gs,ws,?_⟩
    rw [ms,m,List.flatMap_cons]
    simp only [applyEdits,List.foldl_append]

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧
      t.mem = result s q ∧ Footprint s t q ∧ Safe s q (events b s q) := by
  obtain ⟨_,run,⟨abi,status,intact⟩,m⟩ := execute e (plan_path e.valid) (t:=s) rfl
  exact ⟨_,run,abi,status,m,⟨intact.1,intact.2.2.2⟩,safe e.valid⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et req src outEq
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  have same : record b s q = record b t q := by
    funext x
    cases x <;> simp only [record,req,src,outEq]
  rw [events,events,same]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e.valid,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩






end Libp2p.GSAlloc.ARM64
