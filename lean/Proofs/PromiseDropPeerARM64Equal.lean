import Proofs.PromiseDropPeerARM64Memory
import Proofs.PromiseDropPeerARM64Schedule

namespace Libp2p.PromiseDropPeer.ARM64
open Arm64
open VarintLength.ARM64 (ambient StepsN patchState applyStateWrites)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem observed_sites {base : Word} {s : State} {path : List Nat}
    (located : Located base s path) {event : Observation} (seen : event ∈ observePath s path) :
    ∃ i : Fin 15, event.1 = base + BitVec.ofNat 64 (4 * i.val) := by
  induction path generalizing s with
  | nil => cases seen
  | cons i rest ih =>
    obtain ⟨bound, pc, grant, image, running, next⟩ := located
    simp only [observePath, List.mem_cons] at seen
    rcases seen with rfl | later
    · exact ⟨⟨i, bound⟩, pc⟩
    · exact ih next later

private theorem observe_length (s : State) (path : List Nat) :
    (observePath s path).length = path.length := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [observePath, List.length_cons, ih]

private theorem write_cells (s : State) (writes : List Write) (address : Word)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih (patchState s w.1 w.2) (fun z member => separate z (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, separate w (List.mem_cons_self)]


set_option linter.unusedSimpArgs false in
private theorem step_deterministic (base : BitVec 64) {s left right : State}
    (a : Step (program base) s left) (b : Step (program base) s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases a <;> cases b <;> simp_all [noHooks]

private theorem steps_deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have same := step_deterministic base one other
      subst same
      exact ih tail

theorem complete {base : Word} {s : State} {n o : Nat} (e : Entry base s n o) :
    ∃ t, Run base s o t ∧ Matches s o t ∧ t.pc = s.readReg64 .lr ∧
      (events base s o).length ≤ 8 * capacity + 8 ∧
      ∃ p, Located base s p ∧ observePath s p = events base s o ∧ roll s p = t := by
  obtain ⟨t,run,pc,zero,memory,bound,path⟩ := execute base s n o e.geometry e.start e.running
    e.loaded e.query e.header e.stored e.grant
  refine ⟨t,run,⟨zero,memory,?_⟩,pc,bound,path⟩
  rw [memory]
  exact sweep_correct _ _ _ _ _ (capacitySeparation _) (fun _ _ => rfl)

theorem stops : TerminationClaim := by
  intro base s n o e
  obtain ⟨t,run,_,pc,bound,p,loc,obs,rfl⟩ := complete e
  have steps : StepsN (program base) (events base s o).length s (roll s p) := by
    rw [← obs,observe_length]
    exact loc.retirement
  refine ⟨_,run,bound,steps,pc,fun _ other => steps_deterministic base other steps,?_⟩
  intro ev seen
  rw [← obs] at seen
  obtain ⟨i,site⟩ := observed_sites loc seen
  rw [site]
  exact (e.returnOutside i).symm

theorem memory_safe : MemoryClaim := by
  intro base s n o e
  obtain ⟨t,run,post,_⟩ := complete e
  refine ⟨t,run,?_,?_,?_,?_⟩
  · intro ev seen a hit
    rcases List.mem_append.mp seen with early | scan
    · simp only [entryTrace,List.mem_cons,List.not_mem_nil,or_false] at early
      rcases early with rfl|rfl|rfl|rfl|rfl <;> simp [event] at hit
      · subst a; exact ⟨rfl,.inl rfl⟩
      · subst a; exact ⟨rfl,.inr (.inl rfl)⟩
    · exact scan_access _ _ _ _ _ s o (fun j hj => ⟨j,hj,rfl⟩) ev scan a hit
  · rintro a ⟨i,hi,rfl⟩ j
    have fit := peer_field_fits e.geometry hi
    unfold peerBytes at fit
    refine ⟨⟨o + i * recordBytes + j.val,by have := j.isLt; omega⟩,?_⟩
    simp only [record,table,BitVec.ofNat_add,BitVec.add_assoc]
  · intro a outside
    rw [post.2.1]
    exact sweep_frame _ _ _ _ _ _ (fun i hi j h => outside _ ⟨i,hi,rfl⟩ ⟨j,h⟩)
  · intro a
    rw [post.2.1]
    exact sweep_perm _ _ _ _ _ _

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s n o e
    obtain ⟨t,run,post,_⟩ := complete e
    exact ⟨t,run,post⟩
  · intro base s n o e
    obtain ⟨t,run,_,pc,_,p,_,_,rfl⟩ := complete e
    obtain ⟨air,regs⟩ := abi_roll s p
    have sp := congrArg State.sp air
    have live := congrArg State.status air
    exact ⟨_,run,pc,sp,live,regs⟩
  · exact memory_safe
  · exact stops
  · intro base s n o e slots len apart valid
    obtain ⟨t,run,post,_⟩ := complete e
    refine ⟨t,run,post,schedule run slots len apart (fun w hw => (valid w hw).1),?_⟩
    intro a state
    apply write_cells
    intro w hw eq
    exact (valid w hw).2.2.1 (eq ▸ state)
  · intro base s t n o e f state query agree
    obtain ⟨u,left,_⟩ := complete e
    obtain ⟨v,right,_⟩ := complete f
    refine ⟨u,v,left,right,?_⟩
    have same : table s o = table t o := by rw [table,table,state]
    rw [same] at agree
    rw [events,events,state,query,same,scan_agrees _ _ base _ _ _ _ agree]
  · intro base s n o e
    obtain ⟨t,run,post,_,_,p,_,_,rfl⟩ := complete e
    exact ⟨_,run,post,(abi_roll s p).1⟩
  · exact ⟨by decide +kernel,stops⟩
  · intro base s n o e
    obtain ⟨t,run,_,_,_,p,_,_,rfl⟩ := complete e
    have air := (abi_roll s p).1
    have trace := congrArg State.trace air
    exact ⟨_,run,trace,air⟩

#print axioms equal

end Libp2p.PromiseDropPeer.ARM64
