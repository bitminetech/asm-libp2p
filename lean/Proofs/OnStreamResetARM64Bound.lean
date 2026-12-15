import Proofs.OnStreamResetARM64Memory
import Proofs.OnStreamResetARM64Finish
import Requirements.OnStreamResetARM64Equal
namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem traceEq {q : StreamReset.Request} (same : StreamReset.ARM64.ptr s = StreamReset.ARM64.ptr t) (input : StreamReset.ARM64.arg s = StreamReset.ARM64.arg t) (stack : s.sp = t.sp) :
    StreamReset.ARM64.events b s q = StreamReset.ARM64.events b t q := by
  have go (xs : List StreamReset.Node) : StreamReset.ARM64.visits b s q xs = StreamReset.ARM64.visits b t q xs := by
    induction xs with
    | nil => simp [StreamReset.ARM64.visits,StreamReset.ARM64.exitPath,StreamReset.ARM64.frame,same,stack]
    | cons h xs ih => simp only [StreamReset.ARM64.visits,StreamReset.ARM64.before,StreamReset.ARM64.resume,StreamReset.ARM64.middle,StreamReset.ARM64.frame,same,stack,ih]
  simp only [StreamReset.ARM64.events,StreamReset.ARM64.entry,StreamReset.ARM64.frame,input,stack,go]

theorem unique (left : Run b s t q) (right : Run b s u q) : t = u := by
  obtain ⟨x,one,l⟩ := left
  obtain ⟨y,two,g⟩ := right
  cases segment_unique one two rfl
  by_cases h : found q
  · simp only [if_pos h] at l g
    obtain ⟨a,_,ra,_,fa⟩ := l
    obtain ⟨d,_,rd,_,fd⟩ := g
    cases StreamReset.ARM64.unique ra rd
    exact segment_unique fa fd rfl
  simp only [if_neg h] at l g
  exact segment_unique l g rfl

theorem bound (run : Run b s t q) : (events b s q).length ≤ 48 + 942*q.reset.nodes.length := by
  have first : (before b s q).length ≤ 25 := by
    unfold before OnStreamClose.route
    repeat' split
    all_goals simp
  obtain ⟨x,one,l⟩ := run
  simp only [events,List.length_append,show (resume b s).length = 3 from rfl]
  split
  · rename_i h
    rw [if_pos h] at l
    obtain ⟨a,_,r',eq,_⟩ := l
    have lim := StreamReset.ARM64.bound r'
    rw [eq] at lim
    omega
  simp only [List.length_nil]; omega

end Libp2p.OnStreamReset.ARM64
