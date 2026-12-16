import Proofs.ScoreRejectedX86_64Read
namespace Libp2p.ScoreRejected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}



theorem loopUnique {c : Config} {a : Word} (p : Loop r b s c a xs t u) {v : Cpu}
    (l : Loop r b s c a xs t v) : u = v := by
  induction xs generalizing t a with
  | nil => exact segment_unique p l rfl
  | cons x xs ih =>
    rw [Loop] at p l
    obtain ⟨d,k,j,h,g,_,i,tail⟩ := p
    obtain ⟨d',k',j',h',g',_,i',tail'⟩ := l
    cases segment_unique h h' rfl
    cases ScoreInvalid.X86_64.unique g g'
    cases segment_unique i i' rfl
    exact ih tail tail'

theorem unique (x : Run r b s t q) (y : Run r b s u q) : t = u := by
  obtain ⟨a,w,p,g,h⟩ := x
  obtain ⟨a',w',p',g',h'⟩ := y
  cases segment_unique p p' rfl
  cases segment_unique g g' rfl
  exact loopUnique h h'

theorem bound (b : Word) (s : Cpu) (q : Request) :
    (events b s q).1.length + (events b s q).2.flatten.length ≤ 12 + 54*q.rows.length := by
  have len (xs : List Delivery) (a : Word) :
      (schedule b s q.cfg a xs).1.length + (schedule b s q.cfg a xs).2.flatten.length ≤
        5 + 54*xs.length := by
    induction xs generalizing a with
    | nil => simp [schedule,epilogue]
    | cons x xs ih =>
      have step := ScoreInvalid.X86_64.bound (b+2880) (nested s) (charge q.cfg x)
      have tail := ih (a+2)
      simp only [schedule,invoke,resumeTrace,List.length_append,List.flatten_cons,List.length_cons,List.length_nil]
      omega
  have h := len q.rows (first s.regs.rsi)
  simp only [events,initial,initTrace,List.length_append,List.length_cons,List.length_nil]
  omega


end Libp2p.ScoreRejected.X86_64
