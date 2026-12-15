import Proofs.StreamResetX86_64Restore
import Requirements.StreamResetX86_64Equal

namespace Libp2p.StreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem loop_unique {xs : List Node} {v : Cpu} (left : Loop r b s q xs v t)
    (right : Loop r b s q xs v u) : t = u := by
  induction xs generalizing v with
  | nil => exact segment_unique left right rfl
  | cons h xs ih =>
    rw [Loop] at left right
    obtain ⟨a,y,w,l,_,_,_,_,_,m,n,r1⟩ := left
    obtain ⟨a',y',w',l',_,_,_,_,_,m',n',r2⟩ := right
    cases segment_unique l l' rfl
    cases leaf_unique m m' rfl
    cases segment_unique n n' rfl
    exact ih r1 r2

theorem unique (left : Run r b s t q) (right : Run r b s u q) : t = u := by
  obtain ⟨x,l,m⟩ := left
  obtain ⟨x',l',m'⟩ := right
  cases segment_unique l l' rfl
  exact loop_unique m m'

theorem visitBound {xs : List Node} {v : Cpu} (run : Loop r b s q xs v t) :
    (visits b s q xs).length ≤ 12 + 942*xs.length := by
  induction xs generalizing v with
  | nil => exact Nat.le_refl _
  | cons h xs ih =>
    rw [Loop] at run
    obtain ⟨x,y,w,_,e,pt,ar,sp,_,_,_,tail⟩ := run
    have lim := HeapFree.X86_64.bound e
    rw [HeapFree.X86_64.events,pt,ar,sp] at lim
    have sub := ih tail
    simp only [visits,List.length_append,List.length_cons,show (before b s q h).length = 8 from rfl,
      show (resume b s).length = 3 from rfl,middle]
    omega

theorem bound (run : Run r b s t q) : (events b s q).length ≤ 17 + 942*q.nodes.length := by
  obtain ⟨_,_,tail⟩ := run
  have lim := visitBound tail
  simp only [events,List.length_append,show (entry b s).length = 5 from rfl]
  omega

def Safe (b : Val) (s : Cpu) (xs : List Node) :=
  ∀ h ∈ xs, ∀ u : Cpu, u.regs.rdi = s.regs.rdi → u.regs.rsi = slot s → u.regs.rsp = frame s → HeapFree.X86_64.Safe u h (middle b s h)

theorem loop (e : Boundary r b s q) {xs : List Node} (d : ReadyAt b s t q xs) :
    ∃ f, Loop r b s q xs t f ∧ Preserved s f ∧ f.regs.rax = 0#64 ∧
      f.mem = reference write (marshal b s) s.regs.rdi q xs t.mem ∧ Footprint s f q ∧ Safe b s xs := by
  induction xs generalizing t with
  | nil =>
    obtain ⟨f,run,abi,zero,eq,foot⟩ := finish e d
    exact ⟨f,run,abi,zero,eq,foot,by simp [Safe]⟩
  | cons h xs ih =>
    obtain ⟨x,enter,a⟩ := setup e d
    have bd := boundary e d a
    obtain ⟨y,heap,abi,_,mem,mods,safe⟩ := HeapFree.X86_64.verified bd
    obtain ⟨w,resumeRun,ready,freed⟩ := resumeLoop e d a abi mem mods
    obtain ⟨f,tail,kept,status,eq,foot,secured⟩ := ih ready
    have same : HeapFree.X86_64.events (b-36400) x h = middle b s h := by
      rw [HeapFree.X86_64.events,a.state,a.request,a.stack]; rfl
    unfold HeapFree.X86_64.Run at heap
    rw [same] at heap safe
    rw [freed] at eq
    refine ⟨f,?_,kept,status,eq,foot,?_⟩
    · rw [Loop]
      exact ⟨x,y,w,enter,bd,a.state,a.request,a.stack,target a,heap,resumeRun,tail⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · intro u pt ar sp
      simpa only [HeapFree.X86_64.Safe,HeapFree.X86_64.inside,HeapFree.X86_64.allowed,
        a.state,a.request,a.stack,pt,ar,sp] using safe
    exact secured j hj

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0#64 ∧ t.mem = result b s q ∧
      Footprint s t q ∧ Safe b s q.nodes := by
  obtain ⟨x,enter,d,initial⟩ := init e
  obtain ⟨f,tail,kept,status,eq,foot,safe⟩ := loop e d
  rw [initial] at eq
  exact ⟨f,⟨x,enter,tail⟩,kept,status,eq,foot,safe⟩

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have go (xs : List Node) : visits b s q xs = visits b t q xs := by
    induction xs with
    | nil => simp [visits,exitPath,frame,slot,same,stack]
    | cons h xs ih => simp only [visits,before,resume,middle,frame,slot,same,stack,ih]
  exact ⟨_,_,left,right,by simp only [events,entry,frame,slot,same,input,stack,go]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound run,fun h hx => HeapFree.writeBound (e.valid.members h hx).valid,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.StreamReset.X86_64
