import Proofs.RpcPartialX86_64Collect

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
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
    by_cases ok : (PbNext.reference (current c.a.q pos)).found = 1
    · rw [if_pos ok] at last last'
      obtain ⟨_,_,move,rest,_⟩ := last
      obtain ⟨_,_,move',rest',_⟩ := last'
      cases segment_unique move move' rfl
      exact ih rest rest'
    · rw [if_neg ok] at last last'
      exact last.1.trans last'.1.symm

theorem updateCost (c : Call) (r : PbNext.Response) : (updateEvents c r).length ≤ 20 := by
  unfold updateEvents
  dsimp only
  split
  · exact Nat.zero_le _
  split
  · exact of_decide_eq_true rfl
  split
  · exact of_decide_eq_true rfl
  split
  · exact of_decide_eq_true rfl
  split <;> exact of_decide_eq_true rfl

theorem Decoding.bound {es : List Observation}
    (a : Decoding rights c fuel pos s t es) : es.length ≤ 615*fuel := by
  induction fuel generalizing pos s es with
  | zero => exact False.elim a
  | succ fuel ih =>
    rw [Decoding] at a
    obtain ⟨v,w,d,xs,_,call,_,last⟩ := a
    have cost := parserCost call
    have setup : (prepareEvents c).length ≤ 10 := by exact of_decide_eq_true rfl
    have check : (testEvents c (reply c.a.q pos)).length ≤ 5 := by
      unfold testEvents
      split <;> exact of_decide_eq_true rfl
    have inc : (advanceEvents c).length ≤ 10 := by exact of_decide_eq_true rfl
    dsimp only at last
    split at last
    · obtain ⟨_,_,_,rest,rfl⟩ := last
      have more := ih rest
      have change := updateCost c (PbNext.reference (current c.a.q pos))
      simp only [List.length_append]
      omega
    · rw [last.2]
      simp only [List.length_append]
      omega


def EndOfParse (c : Call) (s t : Cpu) : Option Fields → Prop
  | none => At c s t (c.base+994)
  | some f => At c s t (c.base+436) ∧ ∃ n, Contents c.a.q c.frame (view t.mem) n f

theorem parseRun (rights : Rights) (c : Call) (pos fuel : Nat) (f : Fields)
    (g : Geometry c.a) (fit : pos ≤ c.a.q.bytes.length)
    (budget : c.a.q.bytes.length < pos+fuel) :
    ∃ es, ∀ {s t : Cpu}, Boundary rights c s → ScanEnvironment rights c s →
      At c s t (c.base+183) → Untouched c.a (view s.mem) (view t.mem) → Contents c.a.q c.frame (view t.mem) pos f →
      ∃ u, Decoding rights c fuel pos t u es ∧ Untouched c.a (view s.mem) (view u.mem) ∧
        EndOfParse c s u (parse c.a.q.offset c.a.q.bytes fuel pos f) := by
  induction fuel generalizing pos f with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨xs,sch⟩ := (PbNext.schedule (currentValid g.fit fit)).2
    let r := reply c.a.q pos
    let front := prepareEvents c ++ parserTrace c pos xs ++ testEvents c r
    have round : ∀ {s t : Cpu}, Boundary rights c s → ScanEnvironment rights c s →
        At c s t (c.base+183) → Untouched c.a (view s.mem) (view t.mem) → Contents c.a.q c.frame (view t.mem) pos f →
        ∃ a b d, Segment rights c.base t (prepareEvents c) a ∧ ScanRun rights c pos a b xs ∧
        Segment rights c.base b (testEvents c r) d ∧
        At c s d (if r.found = 0 then c.base+436
          else if r.found = 1 then c.base+266 else c.base+994) ∧
        Untouched c.a (view s.mem) (view d.mem) ∧ Contents c.a.q c.frame (view d.mem) pos f ∧
        ResponseAt c.frame (view d.mem) r := by
      intro s t e env h safe slots
      obtain ⟨a,ra,hold,site,ua,sa,off,len⟩ := prepare e h safe slots
      obtain ⟨b,rb,hb,mb⟩ := scan e env hold site fit ua off len sch
      have res : Contents c.a.q c.frame (view b.mem) pos f ∧ ResponseAt c.frame (view b.mem) r := by
        rw [mb]
        exact sa.answer r
      obtain ⟨d,rd,hd,md⟩ := inspectField e hb res.2
      refine ⟨a,b,d,ra,rb,rd,hd,?_,?_⟩
      · rw [md,mb,Call.io]
        simp only [PbNext.layout,BitVec.add_assoc]
        exact ((((((ua.trans ((workspace e).write _ 144 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 152 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 160 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 168 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 176 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 184 (by decide) (by decide) (by decide) _))
      · rw [md]; exact res
    by_cases ok : r.found = 1
    · obtain ⟨progress,limit,valid⟩ := advances g.fit fit ok
      change 0 < r.next.toNat at progress
      have nz : r.found ≠ 0 := by rw [ok];decide
      obtain ⟨tail,go⟩ := ih (pos+r.next.toNat) (update f pos r) limit (by omega)
      refine ⟨front ++ (advanceEvents c ++ updateEvents c r) ++ tail,?_⟩
      intro s t e env h safe slots
      obtain ⟨a,b,d,ra,rb,rd,hd,ud,sd,ans⟩ := round e env h safe slots
      rw [if_neg nz,if_pos ok] at hd
      obtain ⟨v,rv,hv,uv,sv⟩ := collect e hd sd ans limit (fun k => (valid k).1)
      obtain ⟨u,ru,uu,hu⟩ := go e env hv (ud.trans uv) sv
      refine ⟨u,?_,uu,?_⟩
      · rw [Decoding]
        refine ⟨a,b,d,xs,ra,rb,rd,?_⟩
        dsimp only
        rw [if_pos (show (PbNext.reference (current c.a.q pos)).found = 1 from ok)]
        exact ⟨v,tail,rv,ru,rfl⟩
      · rw [parse]
        change EndOfParse c s u (if r.found = 0 then _ else if r.found = 1 then _ else _)
        rw [if_neg nz,if_pos ok]
        exact hu
    refine ⟨front,?_⟩
    intro s t e env h safe slots
    obtain ⟨a,b,d,ra,rb,rd,hd,ud,sd,ans⟩ := round e env h safe slots
    refine ⟨d,?_,ud,?_⟩
    · rw [Decoding]
      refine ⟨a,b,d,xs,ra,rb,rd,?_⟩
      dsimp only
      rw [if_neg (show (PbNext.reference (current c.a.q pos)).found ≠ 1 from ok)]
      exact ⟨rfl,rfl⟩
    rw [parse]
    change EndOfParse c s d (if r.found = 0 then _ else if r.found = 1 then _ else _)
    by_cases empty : r.found = 0
    · rw [if_pos empty] at hd ⊢
      exact ⟨hd,pos,sd⟩
    rw [if_neg empty,if_neg ok] at hd ⊢
    exact hd

end Libp2p.RpcPartial.X86_64
