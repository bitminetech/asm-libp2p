import Proofs.StreamAppendX86_64Memory
import Proofs.StreamAppendX86_64Concurrency

namespace Libp2p.StreamAppend.X86_64

open X86
open VarintLength.X86_64 (StateEq applyStateWrites)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

theorem replay_append (s : Cpu) (left right : List Nat) :
    replay s (left ++ right) = replay (replay s left) right := by
  induction left generalizing s with
  | nil => rfl
  | cons n rest ih => exact ih (step instructions[n]! s)

theorem Ready.append {base stack : Val} {i : Input} {s : Cpu} {left right : List Nat}
    (before : Ready base i stack s left) (after : Ready base i stack (replay s left) right) :
    Ready base i stack s (left ++ right) := by
  induction before with
  | done => exact after
  | next bound loaded live pc observed _ ih => exact .next bound loaded live pc observed (ih after)

theorem execute {base : Val} {i : Input} {s : Cpu} (e : Entry base i s) :
    ∃ t, Ready base i s.regs.rsp s (route i) ∧
      t = replay s (route i) ∧ Completed i s t := by
  obtain ⟨a,aPC,aFields⟩ := runPrefix e
  obtain ⟨b,bPC,bFields⟩ := runBranch e aFields aPC
  obtain ⟨c,cFields⟩ := finish e bFields bPC
  have order : route i = prelude ++ branchRoute i ++ finishRoute := by
    unfold route branchRoute
    cases i.queue.isEmpty <;> decide
  refine ⟨_,?_,rfl,?_⟩
  · rw [order]
    apply (a.append b).append
    rwa [replay_append]
  · rw [order,replay_append,replay_append]
    exact cFields

theorem pathCount (i : Input) : (route i).length = if i.queue.isEmpty then 15 else 14 := by
  cases h : i.queue.isEmpty <;> simp [route,h]

theorem pathBound {i : Input} {k : Nat} (mem : k ∈ route i) : k < 16 := by
  cases h : i.queue.isEmpty <;> simp [route,h] at mem <;> omega

theorem dataFits {i : Input} (v : i.Valid) (stack : Val) {k : Nat} (inside : k < 16)
    {w : Bool} {a : Val} {n : Nat} (seen : (w,a,n) ∈ data i stack k) (j : Fin n) :
    if w then loan i (address a j) else InBytes (address a j) i.query 16 ∨
      InBytes (address a j) i.state i.extent ∨ InBytes (address a j) stack 8 := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact Or.inl ⟨⟨j.val,by have := j.isLt; omega⟩,rfl⟩
  · have eq := List.mem_singleton.mp seen
    cases eq
    refine Or.inl ⟨⟨8+j.val,by have := j.isLt; omega⟩,?_⟩
    simp [address,BitVec.ofNat_add,BitVec.add_assoc]
  · exact (List.not_mem_nil seen).elim
  · have eq := List.mem_singleton.mp seen
    cases eq
    obtain ⟨l,fit,eq⟩ := tailSpan v j
    exact Or.inr (.inl ⟨⟨l,fit⟩,eq⟩)
  · have eq := List.mem_singleton.mp seen
    cases eq
    obtain ⟨l,fit,eq⟩ := bytesSpan v j
    exact Or.inr (.inl ⟨⟨l,fit⟩,eq⟩)
  · have eq := List.mem_singleton.mp seen
    cases eq
    obtain ⟨l,fit,eq⟩ := lengthSpan v j
    exact Or.inr (.inl ⟨⟨l,fit⟩,eq⟩)
  · exact (List.not_mem_nil seen).elim
  · exact (List.not_mem_nil seen).elim
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact ⟨(updatedLink i,i.incoming.offset),by simp [writes],⟨j,rfl⟩⟩
  · exact (List.not_mem_nil seen).elim
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact ⟨(updatedLink i,i.incoming.offset),by simp [writes],⟨j,rfl⟩⟩
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact ⟨(address i.slot tailOffset,i.incoming.offset),by simp [writes],⟨j,rfl⟩⟩
  · exact (List.not_mem_nil seen).elim
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact ⟨(address i.slot bytesOffset,BitVec.ofNat 64 (pending (reference i))),by simp [writes],⟨j,rfl⟩⟩
  · exact (List.not_mem_nil seen).elim
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact .inr (.inr ⟨j,rfl⟩)

theorem peerLeaves (s : Cpu) (writes : List PeerWrite) (a : Val)
    (away : ∀ w ∈ writes, w.1 ≠ a) :
    (applyWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyWrites {s with mem := s.mem.write w.1 w.2} rest).mem.read a = _
    rw [ih _ (fun x m => away x (List.mem_cons_of_mem _ m)), Mem.read_write_ne]
    exact Ne.symm (away w List.mem_cons_self)

theorem protectedData {base : Val} {i : Input} {s : Cpu} (valid : i.Valid)
    {event : Event} (traced : event ∈ callTrace base i s)
    {w : Bool} {a : Val} {n : Nat} (seen : (w,a,n) ∈ event.2) (j : Fin n) :
    Protected base i s (address a j) := by
  obtain ⟨k,member,rfl⟩ := List.mem_map.mp traced
  have contained := dataFits valid s.regs.rsp (pathBound member) seen j
  cases w
  · exact contained.elim (fun isInput => .inr (.inr (.inl isInput)))
      (fun other => other.elim (fun state => .inr (.inl state)) (fun stack => .inr (.inr (.inr stack))))
  · obtain ⟨word,allowed,x,eq⟩ := contained
    obtain ⟨q,bound,relative⟩ := writeSpan valid allowed x
    exact .inr (.inl ⟨⟨q,bound⟩,eq.trans relative⟩)

theorem updatedLink_agrees {i j : Input} (h : Public i j) : updatedLink i = updatedLink j := by
  obtain ⟨state,_,stream,_,isEmpty,tail⟩ := h
  cases a : i.queue.getLast? <;> cases b : j.queue.getLast?
  · simp [updatedLink, a, b, Input.slot, state, stream]
  · have hi := List.getLast?_eq_none_iff.mp a
    simp [hi] at isEmpty
    have hj : j.queue = [] := by simpa using isEmpty.symm
    simp [hj] at b
  · have hj := List.getLast?_eq_none_iff.mp b
    simp [hj] at isEmpty
    have hi : i.queue = [] := by simpa using isEmpty
    simp [hi] at a
  · simp [last, a, b] at tail
    simp [updatedLink, a, b, state, tail]

theorem trace_agrees (base : Val) {i j : Input} (h : Public i j) {s t : Cpu}
    (stack : s.regs.rsp = t.regs.rsp) : callTrace base i s = callTrace base j t := by
  have link := updatedLink_agrees h
  obtain ⟨state,query,stream,incoming,empty,_⟩ := h
  have paths : route i = route j := by simp [route,empty]
  unfold callTrace
  rw [paths,stack]
  apply List.map_congr_left
  intro k member
  have bound := pathBound member
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [eventAt,data,Input.slot,state,query,stream,incoming,link]

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base i s e
    obtain ⟨t,run,rfl,r⟩ := execute e
    refine ⟨_,run.observed,r.result,r.memory,?_,?_,?_,?_,(preservesOwnership i e.wellFormed).1,
      (preservesOwnership i e.wellFormed).2⟩
    · rw [r.memory]
      exact linksAfter i e.wellFormed s.mem e.words
    · rw [r.memory]
      exact headAfter i e.wellFormed s.mem e.words
    · rw [r.memory]
      exact tailAfter i e.wellFormed s.mem
    · rw [r.memory]
      exact countAfter i s.mem
  abi := by
    intro base i s e
    obtain ⟨t,run,rfl,r⟩ := execute e
    exact ⟨_,run.observed,r.pc,r.stack,r.live,r.registers⟩
  memorySafety := by
    intro base i s e
    obtain ⟨t,run,rfl,r⟩ := execute e
    refine ⟨_,run.observed,?_,?_⟩
    · intro a far
      rw [r.memory]
      exact memoryOutside s.mem (writes i) a (fun w used h => far ⟨w,used,h⟩)
    · intro event traced w a n seen j
      obtain ⟨k,member,rfl⟩ := List.mem_map.mp traced
      exact dataFits e.wellFormed s.regs.rsp (pathBound member) seen j
  termination := by
    intro base i s e
    obtain ⟨t,run,rfl,r⟩ := execute e
    have steps := run.retires
    rw [pathCount] at steps
    refine ⟨_,run.observed,steps,fun u other => runs_deterministic other steps,r.pc,?_⟩
    intro event seen eq
    obtain ⟨k,member,rfl⟩ := List.mem_map.mp seen
    have bound : k < offsets.length := pathBound member
    have addr : site base k = base + BitVec.ofNat 64 offsets[k] := by
      unfold site
      rw [getElem!_pos offsets k bound]
    exact e.returnOutside offsets[k] (List.getElem_mem bound) (by
      change site base k = s.mem.readSize .q s.regs.rsp at eq
      rw [addr] at eq
      exact eq.symm)
  concurrency := by
    intro base i s e slots length allowed
    obtain ⟨t,run,rfl,r⟩ := execute e
    have code w (used : w ∈ slots.flatten) (j : Nat) (bound : j < image.length) :
        base + BitVec.ofNat 64 j ≠ w.1 := by
      intro eq
      exact (allowed w used).2 (.inl ⟨⟨j,bound⟩,eq.symm⟩)
    have data w (used : w ∈ slots.flatten) event (seen : event ∈ callTrace base i s)
        write a n (hit : (write,a,n) ∈ event.2) j (bound : j < n) :
        a + BitVec.ofNat 64 j ≠ w.1 := by
      intro eq
      have protectedAddr := protectedData (base := base) (s := s) e.wellFormed seen hit ⟨j,bound⟩
      exact (allowed w used).2 (eq ▸ protectedAddr)
    obtain ⟨u,scheduled,same⟩ := retires_schedule run.observed slots length code data
    refine ⟨_,u,run.observed,r.result,r.memory,scheduled,same,?_⟩
    intro a state
    rw [same.2, ← r.memory]
    exact peerLeaves _ _ a (fun w seen eq => (allowed w seen).2 (.inr (.inl (eq.symm ▸ state))))
  publicTrace := by
    intro base i j s t e f both stack _
    obtain ⟨u,first,rfl,_⟩ := execute e
    obtain ⟨v,last,rfl,_⟩ := execute f
    exact ⟨_,_,first.observed,last.observed,trace_agrees base both stack⟩
  disclosure := by
    intro base i s e
    obtain ⟨t,run,rfl,r⟩ := execute e
    exact ⟨_,run.observed,r.result,r.memory,r.ambientEq,r.oracle⟩
  timing := by
    refine ⟨by decide +kernel,?_⟩
    intro base i s e
    obtain ⟨t,run,rfl,_⟩ := execute e
    exact ⟨_,run.observed,pathCount i ▸ run.retires⟩
  effects := by
    intro base i s e
    obtain ⟨t,run,rfl,r⟩ := execute e
    exact ⟨_,run.observed,r.live,r.ambientEq⟩

end Libp2p.StreamAppend.X86_64
