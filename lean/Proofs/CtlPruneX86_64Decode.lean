import Proofs.CtlPruneX86_64Merge

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


variable {pos fuel : Nat} {f : Fields}

theorem Decoding.unique {es fs : List Observation}
    (a : Decoding rights c fuel pos s t es)
    (b : Decoding rights c fuel pos s u fs) : t = u := by
  induction fuel generalizing pos s es fs with
  | zero => exact False.elim a
  | succ fuel ih =>
    rw [Decoding] at a b
    obtain ⟨v,w,d,xs,prep,call,check,last⟩ := a
    obtain ⟨v',w',d',ys,prep',call',check',last'⟩ := b
    cases segment_unique prep prep' rfl
    cases PbNext.X86_64.unique call.entry call.ran call'.ran
    cases segment_unique check check' rfl
    dsimp only at last last'
    by_cases ok : (PbNext.reference (next c.a.q pos)).found = 1
    · rw [if_pos ok] at last last'
      obtain ⟨_,_,move,rest,_⟩ := last
      obtain ⟨_,_,move',rest',_⟩ := last'
      cases segment_unique move move' rfl
      exact ih rest rest'
    · rw [if_neg ok] at last last'
      exact last.1.trans last'.1.symm

theorem Decoding.bound {es : List Observation}
    (a : Decoding rights c fuel pos s t es) : es.length ≤ 612*fuel := by
  induction fuel generalizing pos s es with
  | zero => exact False.elim a
  | succ fuel ih =>
    rw [Decoding] at a
    obtain ⟨v,w,d,xs,_,call,_,last⟩ := a
    have cost := parserCost call
    have setup : (prepareEvents c).length ≤ 9 := by exact Nat.le_refl _
    have check : (testEvents c).length = 3 := rfl
    have inc : (advanceEvents c).length = 10 := rfl
    dsimp only at last
    split at last
    · obtain ⟨_,_,_,rest,rfl⟩ := last
      have more := ih rest
      have change := updateCost c (PbNext.reference (next c.a.q pos))
      simp only [List.length_append]
      omega
    · rw [last.2]
      simp only [List.length_append]
      omega

structure Parsed (c : Call) (s t : Cpu) (pos : Nat) (f : Fields) : Prop extends
    At c s t (c.base+260) pos f where
  fresh : Inputs c.a (view t.mem).read64 (view t.mem).read8

theorem parseRun (c : Call) (pos fuel : Nat) (f : Fields)
    (v : PbNext.Valid c.a.q.toRequest) (fit : pos ≤ c.a.q.input.length)
    (safe : Safe c.a.q f) (budget : c.a.q.input.length < pos+fuel) :
    ∃ es, ∀ {rights : Rights} {s t : Cpu}, Boundary rights c s → Cursor c s t pos f →
      ∃ u, Decoding rights c fuel pos t u es ∧
        ∃ last, Parsed c s u last (parse c.a.q fuel pos f) := by
  induction fuel generalizing pos f with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨xs,sch⟩ := (PbNext.schedule (validNext v fit)).2
    let front := prepareEvents c ++ parserTrace c pos xs ++ testEvents c
    by_cases ok : (PbNext.reference (next c.a.q pos)).found = 1
    · obtain ⟨progress,limit,updated⟩ := cursorStep v fit safe ok
      obtain ⟨tail,go⟩ := ih _ _ limit updated (by omega)
      refine ⟨front ++ (advanceEvents c ++ updateEvents c (answer c pos)) ++ tail,?_⟩
      intro rights s t e h
      obtain ⟨a,prep,ready⟩ := prepareScan e h
      obtain ⟨b,called,decoded⟩ := scan e ready fit sch
      obtain ⟨d,branch,checked⟩ := test e decoded
      obtain ⟨m,moved,adv⟩ := advance e checked ok limit
      obtain ⟨n,changed,cursor⟩ := update e adv
      obtain ⟨u,rest,last,out⟩ := go e cursor
      refine ⟨u,?_,last,?_⟩
      · rw [Decoding]
        refine ⟨a,b,d,xs,prep,called,branch,?_⟩
        dsimp only
        rw [if_pos ok]
        exact ⟨n,tail,moved.append changed,rest,rfl⟩
      · rw [parse]
        rw [if_pos ok]
        exact out
    · refine ⟨front,?_⟩
      intro rights s t e h
      obtain ⟨a,prep,ready⟩ := prepareScan e h
      obtain ⟨b,called,decoded⟩ := scan e ready fit sch
      obtain ⟨d,branch,checked⟩ := test e decoded
      refine ⟨d,?_,pos,?_⟩
      · rw [Decoding]
        refine ⟨a,b,d,xs,prep,called,branch,?_⟩
        dsimp only
        rw [if_neg ok]
        exact ⟨rfl,rfl⟩
      · rw [parse]
        rw [if_neg ok]
        have final := checked.toAt
        unfold answer at final
        rw [if_neg ok] at final
        exact ⟨final,checked.fresh⟩

end Libp2p.CtlPrune.X86_64
