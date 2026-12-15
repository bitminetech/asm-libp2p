import Proofs.GSAllocX86_64Init
import Requirements.GSAllocX86_64Equal
import Proofs.GSAllocX86_64Start
import Proofs.GSAllocX86_64Grow
import Proofs.GSAllocX86_64Ready
import Proofs.GSAllocX86_64Toolarge
import Proofs.GSAllocX86_64Advance
import Proofs.GSAllocX86_64Exhausted
import Proofs.GSAllocX86_64Take
import Proofs.GSAllocX86_64Split
import Proofs.GSAllocX86_64Finish
import Proofs.GSAllocX86_64TakeNext
import Proofs.GSAllocX86_64Safe
namespace Libp2p.GSAlloc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 45000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

variable {k j pos : Nat}


def Inv (b : Word) (s t : Cpu) (q : Request) : Phase → Prop
  | .entry => t = s
  | .sizing k => Sizing b s t q k
  | .seeking j k => Seeking b s t q j k
  | .selected j k pos => Selected b s t q j k pos
  | .splitting j k pos => Splitting b s t q j k pos
  | .done => Done s t q

theorem Sizing.memEq (h : Sizing b s t q k) : t.mem = s.mem := h.2.2
theorem Seeking.memEq (h : Seeking b s t q j k) : t.mem = s.mem := h.2.2

theorem one (e : Boundary r b s q) {a x d} (step : Legal q a x d) (h : Inv b s t q a) :
    ∃ u, Segment r b t (record b s q x) u ∧ Inv b s u q d ∧
      u.mem = applyEdits write (ptr s) (out s) t.mem (edits q x) := by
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

theorem execute (e : Boundary r b s q) {a xs} (path : Path q a xs) (h : Inv b s t q a) :
    ∃ u, Segment r b t (xs.flatMap (record b s q)) u ∧ Done s u q ∧
      u.mem = applyEdits write (ptr s) (out s) t.mem (xs.flatMap (edits q)) := by
  induction path generalizing t with
  | done => exact ⟨_,.stop _,h,rfl⟩
  | cons step _ ih =>
    obtain ⟨_,g,w,m⟩ := one e step h
    obtain ⟨_,gs,ws,ms⟩ := ih w
    refine ⟨_,g.append gs,ws,?_⟩
    rw [ms,m,List.flatMap_cons]
    simp only [applyEdits,List.foldl_append]

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧
      t.mem = result s q ∧ Footprint s t q ∧ Safe s q (events b s q) := by
  obtain ⟨_,run,⟨abi,status,intact⟩,m⟩ := execute e (plan_path e.valid) (t:=s) rfl
  exact ⟨_,run,abi,status,m,intact,safe e.valid⟩

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et req src stack outEq
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  have same : record b s q = record b t q := by
    funext x
    cases x <;> simp only [record,ptr,arg,stack,req,src,outEq]
  rw [events,events,same]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e.valid,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩






end Libp2p.GSAlloc.X86_64
