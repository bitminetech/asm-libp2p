import Proofs.QEvDropX86_64Serial
import Requirements.QEvDropX86_64Equal

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Copy.X86_64 (byteView)
open VarintPut.X86_64 (Observation)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {base : Val} {s t u : Cpu} {records : Events} {accepted : Nat}

theorem copyAllowed (e : Entry base s records accepted) (h : Ready base s t records accepted)
    (access : (copyTrace base s records accepted).map Copy.X86_64.Observation.access =
      Copy.X86_64.callAccess t) {o : Observation} (mem : o ∈ copyTrace base s records accepted) :
    accessAllowed s records accepted o := by
  have includes : Copy.X86_64.Observation.access o ∈ Copy.X86_64.callAccess t :=
    access ▸ List.mem_map_of_mem mem
  have standard := Copy.X86_64.callAccessBounds (copyEntry e h) includes
  have job := read_job e h.mem h.descriptor
  constructor
  · intro p n hr i hi
    rcases standard.1 p n hr i hi with desc | stack | payload
    · rw [h.descriptor] at desc
      exact .inl (slot_within s 8 48 (by decide) _ desc)
    · rw [h.stack] at stack
      exact .inl (slot_within s 0 8 (by decide) _ stack)
    · rw [job, if_neg (show (wordJob records accepted).mode ≠ 0#64 from by exact (by decide : (1#64 : Val) ≠ 0#64)), h.state] at payload
      exact .inr (.inr payload)
  · intro p n hw i hi
    simp only [Copy.X86_64.callAccess, List.mem_append] at includes
    rcases includes with header | body
    · obtain ⟨j, _, he⟩ := List.mem_map.mp header
      have bad := congrArg Prod.snd he
      change none = o.write at bad
      rw [hw] at bad
      contradiction
    simp only [Copy.X86_64.outcomeAccess, Copy.X86_64.callPlan, job, h.state, planned_range s records accepted e.valid,
      List.mem_append, Copy.X86_64.returnAccess] at body
    rcases body with payload | exit
    · have point := (Copy.X86_64.payloadAccessBounds _ _ _ _ payload).2 p n hw i hi
      have bound := (retained_wellFormed records accepted e.valid).1
      have fit : byteCount (remaining records accepted) < 2^64 := by unfold capacity at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at point
      exact .inr (.inr point)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at exit
      rcases exit with eq | eq
      all_goals
        have bad := congrArg Prod.snd eq
        change o.write = none at bad
        rw [hw] at bad
        contradiction

theorem noAccess (base : Val) (s : Cpu) (i : Nat) :
    accessAllowed s records accepted (event base i Copy.X86_64.quiet) := by
  constructor <;> intro _ _ eq <;> cases eq

theorem scanAllowed (cursor n : Nat) (rest : Events) (bound : cursor + byteCount rest ≤ capacity)
    (widths : ∀ record ∈ rest, 16 ≤ record.length) :
    ∀ o ∈ scanTrace base (partAddress s) cursor rest n, accessAllowed s records accepted o := by
  induction rest generalizing cursor n with
  | nil =>
    cases n <;> simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] <;>
      rintro o (rfl | rfl | rfl | rfl) <;> exact noAccess _ _ _
  | cons record rest ih =>
    cases n with
    | zero =>
      simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false]
      rintro o (rfl | rfl) <;> exact noAccess _ _ _
    | succ n =>
      have len := widths record (by simp)
      rw [byteCount] at bound
      intro o mem
      rw [scanTrace, List.mem_append] at mem
      rcases mem with early | late
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at early
        rcases early with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try exact noAccess _ _ _
        constructor
        · intro p k eq j hj
          cases Option.some.inj eq
          refine .inr (.inr ?_)
          apply subspan (offset := 24) (size := capacity) (by unfold partOffset; omega)
          exact subspan (offset := cursor) (size := 8) (by omega) ⟨j,hj,rfl⟩
        · intro _ _ eq; cases eq
      · exact ih (cursor + record.length) n (by omega) (fun r mem => widths r (by simp [mem])) _ late

theorem allowed (e : Entry base s records accepted) :
    ∀ o ∈ trace base s records accepted, accessAllowed s records accepted o := by
  obtain ⟨t, _, h⟩ := enter e
  obtain ⟨_,_,_,_,_,_,_,access⟩ := call e h
  have save (k idx : Nat) (fit : k+8 ≤ 80) :
      accessAllowed s records accepted (event base idx (none, some (slot s k,8))) := by
    refine ⟨(fun _ _ eq => by cases eq), ?_⟩
    intro p n eq j hj
    cases Option.some.inj eq
    exact .inl (subspan fit ⟨j,hj,rfl⟩)
  intro o mem
  simp only [trace, List.mem_append] at mem
  rcases mem with (((early | loop) | jobs) | copied) | last
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at early
    rcases early with rfl | rfl | rfl | rfl
    all_goals try exact noAccess _ _ _
    · refine ⟨?_, fun _ _ eq => by cases eq⟩
      intro p n eq j hj
      cases Option.some.inj eq
      exact .inr (.inl ⟨j,hj,rfl⟩)
    · refine ⟨?_, fun _ _ eq => by cases eq⟩
      intro p n eq j hj
      cases Option.some.inj eq
      exact .inr (.inr (state_count s _ ⟨j,hj,rfl⟩))
  · exact scanAllowed 0 accepted records (by simpa using e.valid.1) (fun r hr => (e.valid.2 r hr).1) _ loop
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp jobs
    change k ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact noAccess _ _ _
    · refine ⟨(fun _ _ eq => by cases eq), ?_⟩
      intro p n eq j hj
      cases Option.some.inj eq
      exact .inr (.inl ⟨j,hj,rfl⟩)
    · exact save 8 14 (by decide)
    · exact save 16 15 (by decide)
    · exact save 24 16 (by decide)
    · exact save 32 17 (by decide)
    · exact save 40 18 (by decide)
    · exact save 48 19 (by decide)
    · exact save 0 23 (by decide)
  · exact copyAllowed e h access copied
  · simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with rfl | rfl
    · exact noAccess _ _ _
    · refine ⟨?_, fun _ _ eq => by cases eq⟩
      intro p n eq j hj
      cases Option.some.inj eq
      refine .inl ⟨80+j, by omega, ?_⟩
      rw [frame, BitVec.ofNat_add, ← BitVec.add_assoc]
      change _ = s.regs.rsp - 80#64 + 80#64 + _
      rw [BitVec.sub_add_cancel]

end Libp2p.QEvDrop.X86_64
