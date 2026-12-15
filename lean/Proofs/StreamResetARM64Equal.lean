import Requirements.StreamResetARM64Equal
import Proofs.StreamResetARM64Restore

namespace Libp2p.StreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem loop_unique {xs : List Node} {v : State} (left : Loop b s q xs v t)
    (right : Loop b s q xs v u) : t = u := by
  induction xs generalizing v with
  | nil => exact segment_unique left right rfl
  | cons h xs ih =>
    rw [Loop] at left right
    obtain ⟨a,y,w,l,_,_,_,_,m,n,r1⟩ := left
    obtain ⟨a',y',w',l',_,_,_,_,m',n',r2⟩ := right
    cases segment_unique l l' rfl
    cases HeapFree.ARM64.segment_unique m m' rfl
    cases segment_unique n n' rfl
    exact ih r1 r2

theorem unique (left : Run b s t q) (right : Run b s u q) : t = u := by
  obtain ⟨x,l,m⟩ := left
  obtain ⟨x',l',m'⟩ := right
  cases segment_unique l l' rfl
  exact loop_unique m m'

theorem visitBound {xs : List Node} {v : State} (run : Loop b s q xs v t) :
    (visits b s q xs).length ≤ 14 + 942*xs.length := by
  induction xs generalizing v with
  | nil => exact Nat.le_refl _
  | cons h xs ih =>
    rw [Loop] at run
    obtain ⟨x,y,w,_,e,pt,ar,_,_,_,tail⟩ := run
    have lim := HeapFree.ARM64.bound e
    change (HeapFree.ARM64.path _ (ptr x) (arg x) _).length ≤ 922 at lim
    rw [pt,ar] at lim
    have sub := ih tail
    simp only [visits,List.length_append,List.length_cons,show (before b s q h).length = 9 from rfl,
      show (resume b s).length = 3 from rfl,middle]
    omega

theorem bound (run : Run b s t q) : (events b s q).length ≤ 20 + 942*q.nodes.length := by
  obtain ⟨_,_,tail⟩ := run
  have lim := visitBound tail
  simp only [events,List.length_append,show (entry b s).length = 6 from rfl]
  omega

def Safe (b : Word) (s : State) (xs : List Node) :=
  ∀ h ∈ xs, ∀ u, ptr u = ptr s → arg u = frame s+24 → HeapFree.ARM64.Safe u h (middle b s h)

theorem loop (e : CallBoundary b s q) {xs : List Node} (d : ReadyAt b s t q xs) :
    ∃ f, Loop b s q xs t f ∧ Preserved s f ∧ ptr f = 0 ∧
      f.mem = reference Memory.write64 (marshal s) (ptr s) q xs t.mem ∧ Footprint s f q ∧ Safe b s xs := by
  induction xs generalizing t with
  | nil =>
    obtain ⟨f,run,abi,zero,eq,foot⟩ := finish e d
    exact ⟨f,run,abi,zero,eq,foot,by simp [Safe]⟩
  | cons h xs ih =>
    obtain ⟨x,enter,a⟩ := setup e d
    have bd := boundary e d a
    obtain ⟨y,heap,abi,_,mem,_,safe⟩ := HeapFree.ARM64.verified bd
    obtain ⟨w,resumeRun,ready,freed⟩ := resumeLoop e d a abi mem
    obtain ⟨f,tail,kept,status,eq,foot,secured⟩ := ih ready
    have same : HeapFree.ARM64.events (b-35472) x h = middle b s h := by
      change HeapFree.ARM64.path _ (ptr x) (arg x) _ = _
      rw [a.state,a.request]; rfl
    unfold HeapFree.ARM64.Run at heap
    rw [same] at heap safe
    rw [freed] at eq
    refine ⟨f,?_,kept,status,eq,foot,?_⟩
    · rw [Loop]
      exact ⟨x,y,w,enter,bd,a.state,a.request,a.link,heap,resumeRun,tail⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · intro u pt ar o ho a' ha
      change HeapFree.ARM64.Inside (ptr u) (arg u) _ _
      rw [pt,ar,←a.state,←a.request]
      exact safe o ho a' ha
    exact secured j hj

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result s q ∧
      Footprint s t q ∧ Safe b s q.nodes := by
  obtain ⟨x,enter,d,initial⟩ := init e
  obtain ⟨f,tail,kept,status,eq,foot,safe⟩ := loop e d
  rw [initial] at eq
  exact ⟨f,⟨x,enter,tail⟩,kept,status,eq,foot,safe⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have go (xs : List Node) : visits b s q xs = visits b t q xs := by
    induction xs with
    | nil => simp [visits,exitPath,frame,same,stack]
    | cons h xs ih => simp only [visits,before,resume,middle,frame,same,stack,ih]
  exact ⟨_,_,left,right,by simp only [events,entry,frame,input,stack,go]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound run,fun h hx => HeapFree.writeBound (e.valid.members h hx).valid,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩


end Libp2p.StreamReset.ARM64
