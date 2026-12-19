import Proofs.CtlPruneRISCV64Merge
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem layout (i : Fin 103) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 103, a = siteAt i := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp inText
  exact ⟨⟨i,h⟩,rfl⟩

theorem cancelAdd {a b d : Word} (h : a + b = a + d) : b = d := by bv_omega

theorem distinct {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites) (base : Word)
    (eq : some (base + word a.offset) = some (base + word b.offset)) : a = b := by
  obtain ⟨i,rfl⟩ := locate ha
  obtain ⟨j,rfl⟩ := locate hb
  rw [layout,layout] at eq
  have hx := cancelAdd (Option.some.inj eq)
  have n := congrArg BitVec.toNat hx
  simp only [word,BitVec.toNat_ofNat] at n
  exact congrArg siteAt (Fin.ext (by omega))


theorem segment_unique {base stop : Word} {xs ys : List Observation}
    (one : Segment base stop s xs t) (two : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction one generalizing u ys with
  | done => cases two <;> simp_all
  | next a _ inside pc _ _ retire _ ih =>
    cases two with
    | done => simp at len
    | next b _ inside' pc' _ _ retire' rest =>
      cases distinct inside inside' _ (pc.symm.trans pc')
      cases (EStateM.Result.ok.inj (retire.symm.trans retire')).2
      exact ih rest (Nat.succ.inj len)




variable {pos fuel : Nat} {f : Fields}

theorem Decoding.unique {es fs : List Observation}
    (a : Decoding c p fuel pos s t es)
    (b : Decoding c p fuel pos s u fs) : t = u := by
  induction fuel generalizing pos s es fs with
  | zero => exact False.elim a
  | succ fuel ih =>
    rw [Decoding] at a b
    obtain ⟨v,w,d,xs,prep,call,check,last⟩ := a
    obtain ⟨v',w',d',ys,prep',call',check',last'⟩ := b
    cases segment_unique prep prep' rfl
    cases PbNext.RISCV64.unique call.ran call'.ran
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
    (a : Decoding c p fuel pos s t es) : es.length ≤ 612*fuel := by
  induction fuel generalizing pos s es with
  | zero => exact False.elim a
  | succ fuel ih =>
    rw [Decoding] at a
    obtain ⟨v,w,d,xs,_,call,_,last⟩ := a
    have cost := parserCost call
    have setup : (prepareEvents c).length ≤ 9 := by exact Nat.le_succ _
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

structure Parsed (c : Call) (p : Mapping) (s t : Machine) (pos : Nat) (f : Fields) : Prop extends
    At c p s t (c.base+224) pos f where
  fresh : Inputs c.a (view p t).read64 (view p t).read8

theorem parseRun (c : Call) (pos fuel : Nat) (f : Fields)
    (v : PbNext.Valid c.a.q.toRequest) (fit : pos ≤ c.a.q.input.length)
    (safe : Safe c.a.q f) (budget : c.a.q.input.length < pos+fuel) :
    ∃ es, ∀ {p : Mapping} {s t : Machine}, Boundary c p s → Cursor c p s t pos f →
      ∃ u, Decoding c p fuel pos t u es ∧
        ∃ last, Parsed c p s u last (parse c.a.q fuel pos f) := by
  induction fuel generalizing pos f with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨xs,sch⟩ := (PbNext.schedule (validNext v fit)).2
    let front := prepareEvents c ++ parserTrace c pos xs ++ testEvents c
    by_cases ok : (PbNext.reference (next c.a.q pos)).found = 1
    · obtain ⟨progress,limit,updated⟩ := cursorStep v fit safe ok
      obtain ⟨tail,go⟩ := ih _ _ limit updated (by omega)
      refine ⟨front ++ (advanceEvents c ++ updateEvents c (answer c pos)) ++ tail,?_⟩
      intro p s t e h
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
      intro p s t e h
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

end Libp2p.CtlPrune.RISCV64
