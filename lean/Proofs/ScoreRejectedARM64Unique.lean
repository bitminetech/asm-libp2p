import Proofs.ScoreRejectedARM64Read
namespace Libp2p.ScoreRejected.ARM64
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
variable {r : Delivery} {rs : List Delivery}



theorem loopUnique {c : Config} {a : Word} (x : Loop b s c a rs t u) {v : State}
    (y : Loop b s c a rs t v) : u = v := by
  induction rs generalizing t a with
  | nil => exact segment_unique x y rfl
  | cons r rs ih =>
    rw [Loop] at x y
    obtain ⟨d,k,l,h,g,_,j,tail⟩ := x
    obtain ⟨d',k',l',h',g',_,j',tail'⟩ := y
    cases segment_unique h h' rfl
    cases ScoreInvalid.ARM64.unique g g'
    cases segment_unique j j' rfl
    exact ih tail tail'

theorem unique (x : Run b s t q) (y : Run b s u q) : t = u := by
  obtain ⟨a,w,r,g,h⟩ := x
  obtain ⟨a',w',r',g',h'⟩ := y
  cases segment_unique r r' rfl
  cases segment_unique g g' rfl
  exact loopUnique h h'

theorem bound (b : Word) (s : State) (q : Request) :
    (events b s q).1.length + (events b s q).2.flatten.length ≤ 13 + 53*q.rows.length := by
  have len (xs : List Delivery) (a : Word) :
      (schedule b s q.cfg a xs).1.length + (schedule b s q.cfg a xs).2.flatten.length ≤
        4 + 53*xs.length := by
    induction xs generalizing a with
    | nil => simp [schedule,epilogue]
    | cons x xs ih =>
      have step := ScoreInvalid.ARM64.bound (b+2784) (inner s) (charge q.cfg x)
      have tail := ih (a+2)
      simp only [schedule,invoke,resumeTrace,List.length_append,List.flatten_cons,List.length_cons,List.length_nil]
      omega
  have h := len q.rows (first (input s))
  simp only [events,initial,initTrace,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.ScoreRejected.ARM64
