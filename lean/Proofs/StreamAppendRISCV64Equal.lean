import Proofs.StreamAppendRISCV64Suffix
import Proofs.StreamAppendRISCV64Memory
import Proofs.StreamAppendRISCV64Interleavings

namespace Libp2p.StreamAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Observation word)
open VarintLength.RISCV64 (applyPeerWrites patchByte patchWord)

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem PrefixPath.then {c : Call} {p : Placement} {s t u : Machine} {a b : List Observation}
    (pre : PrefixPath c p a s t) (post : ClosedExecution c (PeerSafe c p) t b u) :
    ClosedExecution c (PeerSafe c p) s (a ++ b) u := by
  induction pre with
  | done => exact post
  | next step rest ih => exact .next step (ih post)

theorem execute {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    ∃ t, ClosedExecution c (PeerSafe c p) s (trace c) t ∧ Stable p s t ∧
      t.regs.get? .PC = some c.stop ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (referenceState c.input p s).mem := by
  obtain ⟨a,pre⟩ := runPrefix e
  obtain ⟨b,body⟩ := runBranch e pre
  obtain ⟨t,result⟩ := suffix e body
  refine ⟨t,?_,result.stable,result.pc,result.status,result.memory⟩
  have all := pre.run.then (body.path.then result.run)
  have order : route c = [0,1,2,3,4,5,6,7] ++ (branchPath c ++ suffixPath) := by
    unfold route branchPath suffixPath
    cases c.input.queue.isEmpty <;> rfl
  simpa only [trace,order,List.map_append] using all

theorem uniqueSite (c : Call) {a b : Fin 18} (same : sitePC c a = sitePC c b) : a = b := by
  unfold sitePC address at same
  rw [BitVec.add_comm c.base _, BitVec.add_comm c.base _] at same
  have offset := congrArg (fun x : Address => x - c.base) same
  simp only [BitVec.add_sub_cancel] at offset
  exact (show ∀ a b : Fin 18, BitVec.ofNat 64 (siteAt a).offset =
    BitVec.ofNat 64 (siteAt b).offset → a = b by decide +kernel) a b offset

theorem Retires.unique {c : Call} {s t : Machine} {a : List Observation}
    (run : Retires c a s t) {u : Machine} {b : List Observation} (other : Retires c b s u) :
    b = a ∧ u = t := by
  induction run generalizing u b with
  | done state ret =>
    cases other with
    | done => exact ⟨rfl,rfl⟩
    | next step _ =>
      obtain ⟨_,notYet,_,_,_,_,_⟩ := step.execution
      exact (notYet ret).elim
  | next step rest ih =>
    obtain ⟨n,before,pc,_,_,endStep,seen⟩ := step.execution
    cases other with
    | done stopped ret => exact (before ret).elim
    | next step' rest' =>
      obtain ⟨m,_,pc',_,_,endStep',seen'⟩ := step'.execution
      have same := uniqueSite c (Option.some.inj (pc.symm.trans pc'))
      subst m
      have next := (EStateM.Result.ok.inj (endStep.symm.trans endStep')).2
      cases next
      obtain ⟨traceEq,endEq⟩ := ih rest'
      refine ⟨?_,endEq⟩
      rw [seen,seen',traceEq]

theorem Retires.beforeReturn {c : Call} {s t : Machine} {a : List Observation}
    (run : Retires c a s t) : ∀ event ∈ a, event.pc ≠ c.stop := by
  induction run with
  | done => simp
  | next step _ ih =>
    intro event hit
    rcases List.mem_cons.mp hit with rfl | h
    · obtain ⟨n,notYet,pc,_,_,_,found⟩ := step.execution
      rw [found]
      intro same
      exact notYet (pc.trans (congrArg some same))
    · exact ih event h

theorem unchangedOutside (c : Call) (p : Placement) (s : Machine) (a : Address)
    (outside : ¬ Loan c p a) :
    (referenceState c.input p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  unfold referenceState
  generalize list : writes c.input = ws
  have safe : ∀ w ∈ ws, ∀ j < 8, a ≠ address (p.physical w.1) j := by
    intro w member j bound eq
    exact outside ⟨w,list ▸ member,j,bound,eq⟩
  clear list outside
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih _ (fun v member => safe v (List.mem_cons_of_mem _ member))]
    exact ShellPollSet.RISCV64.patchWord_outside _ _ _ _ (safe w List.mem_cons_self)

theorem peersLeave (s : Machine) (a : Address) (ws : PeerWrites)
    (separate : ∀ w ∈ ws, a ≠ w.1) :
    (applyPeerWrites s ws).mem[a.toNat]? = s.mem[a.toNat]? := by
  induction ws generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyPeerWrites (patchByte s w.1 w.2) rest).mem[a.toNat]? = _
    rw [ih _ (fun x m => separate x (List.mem_cons_of_mem _ m))]
    have unequal : w.1.toNat ≠ a.toNat :=
      fun eq => separate w List.mem_cons_self (BitVec.eq_of_toNat_eq eq).symm
    simp [patchByte,Std.ExtHashMap.getElem?_insert,unequal]

theorem ownedWrite {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {w : Word × Word} (allowed : w ∈ writes c.input) (j : Fin 8) :
    Loan c p (p.physical (address w.1 j)) :=
  ⟨w,allowed,j,j.isLt,e.contiguous w allowed j j.isLt⟩

theorem dataFits {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {event : Observation} (traced : event ∈ trace c) {w : Bool} {a : Address} {n : Nat}
    (seen : event.data = some (w,a,n)) (j : Fin n) :
    if w then Loan c p (p.physical (address a j)) else
      (∃ k < 16, address a j = address c.input.query k) ∨
      (∃ k < c.input.extent, address a j = address c.input.state k) := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp traced
  change data c.input k.val = some (w,a,n) at seen
  have isSite : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨
      k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨ k.val = 10 ∨ k.val = 11 ∨
      k.val = 12 ∨ k.val = 13 ∨ k.val = 14 ∨ k.val = 15 ∨ k.val = 16 ∨ k.val = 17 := by
    have h := k.isLt
    omega
  rcases isSite with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at seen <;> simp only [data,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at seen <;>
    obtain ⟨rfl,rfl,rfl⟩ := seen
  · exact .inl ⟨j,by have := j.isLt; omega,rfl⟩
  · refine .inl ⟨8+j.val,by have := j.isLt; omega,?_⟩
    simp [address,BitVec.ofNat_add,BitVec.add_assoc]
  · exact .inr (tailSpan e.wellFormed j)
  · exact .inr (bytesSpan e.wellFormed j)
  · exact .inr (lengthSpan e.wellFormed j)
  · exact ownedWrite e (linkAllowed c.input) j
  · exact ownedWrite e (linkAllowed c.input) j
  · exact ownedWrite e (tailAllowed c.input) j
  · exact ownedWrite e (countAllowed c.input) j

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

theorem traceAgrees {c d : Call} (base : c.base = d.base) (h : Public c.input d.input) :
    trace c = trace d := by
  have link := updatedLink_agrees h
  obtain ⟨state,query,stream,incoming,empty,_⟩ := h
  have routes : route c = route d := by simp [route,empty]
  unfold trace
  rw [routes]
  apply List.map_congr_left
  intro k member
  have sameData : data c.input k.val = data d.input k.val := by
    let n := k.val
    change data c.input n = data d.input n
    have bound : n < 18 := k.isLt
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
      n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨
      n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
    rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp only [h,data,Input.slot,state,query,stream,incoming,link]
  simp only [expectedEvent,sitePC,base,sameData]

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro c p s e
    obtain ⟨t,run,_,_,status,mem⟩ := execute e
    have words : QEvent.RISCV64.word p t = QEvent.RISCV64.word p (referenceState c.input p s) := by
      unfold QEvent.RISCV64.word
      rw [show p.view t = p.view (referenceState c.input p s) by simp only [Placement.view,mem]]
    refine ⟨t,run.serial,status,mem,?_,?_,?_,?_,
      (preservesOwnership c.input e.wellFormed).1,(preservesOwnership c.input e.wellFormed).2⟩
    · rw [words]; exact linksAfter e
    · rw [words]; exact headAfter e
    · rw [words]; exact tailAfter e
    · rw [words]; exact countAfter e
  abi := by
    intro c p s e
    obtain ⟨t,run,live,pc,_,_⟩ := execute e
    exact ⟨t,run.serial,pc,live.1.registers⟩
  memorySafety := by
    intro c p s e
    obtain ⟨t,run,_,_,_,mem⟩ := execute e
    refine ⟨t,run.serial,?_,?_⟩
    · intro a outside
      rw [mem]
      exact unchangedOutside c p s a outside
    · intro event traced w a n seen j
      exact dataFits e traced seen j
  termination := by
    intro c p s e
    obtain ⟨t,run,_,pc,_,_⟩ := execute e
    exact ⟨t,run.serial,fun ev u alt => run.serial.unique alt,pc,run.serial.beforeReturn⟩
  concurrency := by
    intro c p s e slots size permitted
    obtain ⟨t,run,_,_,status,mem⟩ := execute e
    refine ⟨t,run.serial,status,mem,run.schedule slots size permitted,?_⟩
    intro j bound
    rw [peersLeave t _ slots.flatten (fun w used => (permitted w used).2.2.1 j bound),mem]
  publicTrace := by
    intro c d p q s t e f base pub _
    obtain ⟨u,a,_,_,_,_⟩ := execute e
    obtain ⟨v,b,_,_,_,_⟩ := execute f
    exact ⟨u,v,a.serial,b.serial,traceAgrees base pub⟩
  disclosure := by
    intro c p s e
    obtain ⟨t,run,live,_,status,mem⟩ := execute e
    exact ⟨t,run.serial,status,mem,live.1⟩
  timing := by
    refine ⟨by decide +kernel,?_⟩
    intro c p s e
    obtain ⟨t,run,_,_,_,_⟩ := execute e
    refine ⟨t,run.serial,?_⟩
    unfold trace
    rw [List.length_map]
    unfold route
    cases c.input.queue.isEmpty <;> decide
  effects := by
    intro c p s e
    obtain ⟨t,run,live,_,_,mem⟩ := execute e
    exact ⟨t,run.serial,live,mem⟩

end Libp2p.StreamAppend.RISCV64
