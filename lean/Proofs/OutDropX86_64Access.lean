import Proofs.OutDropX86_64Serial

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

open MplexHeader (subspan)
open Copy.X86_64 (Access)

theorem nestedAccess {base : Val} {s : Cpu} (e : Entry base s)
    (valid : accepts (length s) (count s)) {event : Observation}
    (member : event ∈ Copy.X86_64.Trace (calleeState base s)) :
    VarintPut.X86_64.Within (Readable s) (Writable s) event := by
  let t := calleeState base s
  have entry := copyEntry e
  obtain ⟨_, _, _, _, _, _, _, _, access⟩ :=
    Copy.X86_64.invoke entry.imageLoaded entry.live entry.pc entry.codePC entry.canReturn
      entry.returnOutside (fun _ _ _ => Copy.X86_64.payloadRightsFromLayout entry.layout
        (fun i h => entry.stateMatch.symm ▸ entry.codeSeparate i h)
        (fun i h => entry.stateMatch.symm ▸ entry.stackSeparate i h))
  have included : Copy.X86_64.Observation.access event ∈ Copy.X86_64.callAccess t := by
    rw [← access]
    exact List.mem_map_of_mem member
  have standard := Copy.X86_64.callAccessBounds entry included
  constructor
  · intro p n hr i hi
    rcases standard.1 p n hr i hi with desc | stack | payload
    · exact .inl (subspan (offset := 8) (size := 48) (by decide) desc)
    · obtain ⟨k, hk, eq⟩ := stack
      exact .inl ⟨k, by omega, eq⟩
    · simp [descriptor] at payload
      exact .inr (.inr (subspan (offset := 8) (size := capacity) (by omega) payload))
  · intro p n hw i hi
    simp only [Copy.X86_64.callAccess, List.mem_append] at included
    rcases included with header | body
    · obtain ⟨j, _, he⟩ := List.mem_map.mp header
      have bad := congrArg Prod.snd he
      change none = event.write at bad
      rw [hw] at bad
      contradiction
    simp only [Copy.X86_64.outcomeAccess, List.mem_append, Copy.X86_64.returnAccess] at body
    rcases body with payload | exit
    · cases plan : (Copy.X86_64.callPlan t).2 with
      | none => rw [plan] at payload; cases payload
      | some r =>
        obtain ⟨src, dst, nbytes⟩ := r
        rw [plan] at payload
        have point := (Copy.X86_64.payloadAccessBounds _ _ _ _ payload).2 p n hw i hi
        obtain ⟨r, resolved, _, dest, size⟩ := Copy.plan_ranges entry.layout plan
        rw [exactJob base s valid, copy_plan valid] at resolved
        cases Option.some.inj resolved
        have addr : state s + 8#64 = dst := BitVec.eq_of_toNat_eq dest
        have countEq : length s - count s = nbytes.toNat := size
        refine .inr ⟨valid, .inr ?_⟩
        rw [addr, countEq]
        exact point
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at exit
      rcases exit with eq | eq
      all_goals
        have bad := congrArg Prod.snd eq
        change event.write = none at bad
        rw [hw] at bad
        contradiction

theorem wrapperAccess (base : Val) (s : Cpu) (i : Nat)
    (publishOK : i = 24 → accepts (length s) (count s)) :
    VarintPut.X86_64.Within (Readable s) (Writable s) (wrapperEvent base s i) := by
  have slotWrite (k : Fin 10) (j : Nat) (hj : j < 8) :
      Writable s (slot s k.val + BitVec.ofNat 64 j) :=
    .inl (subspan (offset := 8*k.val) (size := 8) (by have := k.isLt; omega) ⟨j,hj,rfl⟩)
  have slotRead (k : Fin 11) (j : Nat) (hj : j < 8) :
      Readable s (slot s k.val + BitVec.ofNat 64 j) := .inl (slotSpan s k ⟨j,hj,rfl⟩)
  constructor
  · intro p n h j hj
    simp only [wrapperEvent] at h
    split at h <;> try contradiction
    all_goals
      cases Option.some.inj h
      first
      | exact .inr (.inl ⟨j,hj,rfl⟩)
      | exact .inr (.inr ⟨j,by omega,rfl⟩)
      | exact slotRead 8 j hj
      | exact slotRead 9 j hj
      | rw [← stackReturn s]; exact slotRead 10 j hj
  · intro p n h j hj
    simp only [wrapperEvent] at h
    split at h <;> try contradiction
    all_goals
      cases Option.some.inj h
      first
      | exact slotWrite 1 j hj
      | exact slotWrite 2 j hj
      | exact slotWrite 3 j hj
      | exact slotWrite 4 j hj
      | exact slotWrite 5 j hj
      | exact slotWrite 6 j hj
      | exact slotWrite 8 j hj
      | exact slotWrite 9 j hj
      | exact .inl ⟨j,by omega,rfl⟩
      | exact .inr ⟨publishOK rfl, .inl ⟨j,hj,rfl⟩⟩

theorem allAccess {base : Val} {s : Cpu} (e : Entry base s)
    (event : Observation) (seen : event ∈ trace base s) :
    VarintPut.X86_64.Within (Readable s) (Writable s) event := by
  unfold trace at seen
  split at seen
  · obtain ⟨i, mem, rfl⟩ := List.mem_map.mp seen
    apply wrapperAccess
    intro eq
    simp [eq] at mem
  · rename_i small
    split at seen
    · obtain ⟨i, mem, rfl⟩ := List.mem_map.mp seen
      apply wrapperAccess
      intro eq
      simp [eq] at mem
    · rename_i fits
      have valid : accepts (length s) (count s) := ⟨Nat.le_of_not_gt fits, Nat.le_of_not_gt small⟩
      simp only [List.mem_append] at seen
      rcases seen with (head | inner) | tail
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp head
        exact wrapperAccess base s i (fun _ => valid)
      · exact nestedAccess e valid inner
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp tail
        exact wrapperAccess base s i (fun _ => valid)

end Libp2p.OutDrop.X86_64
