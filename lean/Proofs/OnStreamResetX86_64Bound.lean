import Proofs.OnStreamResetX86_64Memory
import Proofs.OnStreamResetX86_64Finish
import Requirements.OnStreamResetX86_64Equal
namespace Libp2p.OnStreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem traceEq {q : StreamReset.Request} (same : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi) (stack : s.regs.rsp = t.regs.rsp) :
    StreamReset.X86_64.events b s q = StreamReset.X86_64.events b t q := by
  have go (xs : List StreamReset.Node) : StreamReset.X86_64.visits b s q xs = StreamReset.X86_64.visits b t q xs := by
    induction xs with
    | nil => simp [StreamReset.X86_64.visits,StreamReset.X86_64.exitPath,StreamReset.X86_64.frame,StreamReset.X86_64.slot,same,stack]
    | cons h xs ih => simp only [StreamReset.X86_64.visits,StreamReset.X86_64.before,StreamReset.X86_64.resume,StreamReset.X86_64.middle,StreamReset.X86_64.frame,StreamReset.X86_64.slot,same,stack,ih]
  simp only [StreamReset.X86_64.events,StreamReset.X86_64.entry,StreamReset.X86_64.frame,StreamReset.X86_64.slot,same,input,stack,go]

theorem unique (left : Run r b s t q) (right : Run r b s u q) : t = u := by
  obtain ⟨x,one,l⟩ := left
  obtain ⟨y,two,g⟩ := right
  cases segment_unique one two rfl
  by_cases h : found q
  · simp only [if_pos h] at l g
    obtain ⟨a,_,ra,_,fa⟩ := l
    obtain ⟨d,_,rd,_,fd⟩ := g
    cases StreamReset.X86_64.unique ra rd
    exact segment_unique fa fd rfl
  simp only [if_neg h] at l g
  exact segment_unique l g rfl

theorem bound (run : Run r b s t q) : (events b s q).length ≤ 41 + 942*q.reset.nodes.length := by
  have first : (before b s q).length ≤ 21 := by
    unfold before OnStreamClose.route
    repeat' split
    all_goals simp
  obtain ⟨x,one,l⟩ := run
  simp only [events,List.length_append,show (resume b s).length = 3 from rfl]
  split
  · rename_i h
    rw [if_pos h] at l
    obtain ⟨a,_,r',eq,_⟩ := l
    have lim := StreamReset.X86_64.bound r'
    rw [eq] at lim
    omega
  simp only [List.length_nil]; omega

end Libp2p.OnStreamReset.X86_64
