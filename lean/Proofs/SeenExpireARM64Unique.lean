import Proofs.SeenExpireARM64Loop
namespace Libp2p.SeenExpire.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Row} {rs : List Row}


theorem loopUnique {c : Config} {x : State}
    (h : Loop b s c rs x t) (g : Loop b s c rs x u) : t = u := by
  induction rs generalizing x with
  | nil =>
    rw [Loop] at h g
    obtain ⟨a,f,l⟩ := h
    obtain ⟨a',f',l'⟩ := g
    cases segment_unique f f' rfl
    exact segment_unique l l' rfl
  | cons r rs ih =>
    rw [Loop] at h g
    obtain ⟨a,w,f,k,l⟩ := h
    obtain ⟨a',w',f',k',l'⟩ := g
    cases segment_unique f f' rfl
    cases segment_unique k k' rfl
    split at l
    · rename_i test
      rw [if_pos test] at l'
      obtain ⟨d,y,z,i,j,_,back,tail⟩ := l
      obtain ⟨d',y',z',i',j',_,back',tail'⟩ := l'
      cases segment_unique i i' rfl
      cases SeenDropTail.ARM64.unique j j'
      cases segment_unique back back' rfl
      exact ih tail tail'
    · rename_i test
      rw [if_neg test] at l'
      exact segment_unique l l' rfl

theorem unique (h : Run b s t q) (g : Run b s u q) : t = u := by
  obtain ⟨a,f,l⟩ := h
  obtain ⟨a',f',l'⟩ := g
  cases segment_unique f f' rfl
  exact loopUnique l l'

theorem bound (e : CallBoundary b s q) :
    (events b s q).length ≤ 16 + (32 + 1000*(2*q.cfg.capacity))*q.rows.length := by
  have aux (xs : List Row) (v : ValidRows q.cfg xs) :
      (schedule b s q.cfg xs).length ≤ 9 + (32 + 1000*(2*q.cfg.capacity))*xs.length := by
    induction xs with
    | nil => simp [schedule,inspectCount,epilogue]
    | cons r rs ih =>
      rw [ValidRows] at v
      rw [schedule,List.length_cons,Nat.mul_succ]
      by_cases test : expired q.cfg r = true
      · have st := (v.2 test).1
        have step := ih (v.2 test).2
        have slots : r.del.slots = 2*q.cfg.capacity := v.1.slots
        have bd := IdxDel.ARM64.traceBound (b+45520+24) (ptr s) (arg s) (input s) 0 st
        change (IdxDel.ARM64.events (b+45520+24) s r.del).length ≤ 1000*r.del.slots at bd
        simp only [if_pos test,SeenDropTail.ARM64.events,SeenDropTail.ARM64.prologue,dropRequest,
          Nat.succ_ne_zero,if_false,inspectCount,inspectTime,invoke,List.length_append,List.length_cons,
          List.length_nil]
        omega
      · simp only [if_neg test,inspectCount,inspectTime,epilogue,List.length_append,List.length_cons,
          List.length_nil]
        omega
  have bd := aux q.rows e.valid.rows
  simp only [events,initial,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.SeenExpire.ARM64
