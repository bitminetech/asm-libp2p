import Requirements.QOpenedX86_64Equal
import Proofs.QOpenedX86_64Verified

namespace Libp2p.QOpened.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request}


local instance boundPlacement : Stream.X86_64.Placement := streamPlacement
local instance boundResetPlacement : QReset.X86_64.Placement := qResetPlacement


private theorem resolveUnique {es : List QConnOf.X86_64.Event}
    (h : QConnOf.X86_64.Retires b es s t) (g : QConnOf.X86_64.Retires b es s u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next first _ ih =>
    cases g with
    | next second rest =>
      have eq : ∀ {m x y : Cpu} {ev ev2 : QConnOf.X86_64.Event},
          QConnOf.X86_64.ObservedStep b m x ev →
          QConnOf.X86_64.ObservedStep b m y ev2 → x = y := by
        intro m x y ev ev2 l r
        cases l with
        | exec _ _ f =>
          cases r with
          | exec _ _ g => exact congrArg (fun k => X86.step k m) (Option.some.inj (f.symm.trans g))
      cases eq first second
      exact ih rest

private theorem bindUnique {es : List QStreamBind.X86_64.Event}
    (h : QStreamBind.X86_64.Retires b es s t) (g : QStreamBind.X86_64.Retires b es s u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next first _ ih =>
    cases g with
    | next second rest =>
      have eq : ∀ {m x y : Cpu} {ev ev2 : QStreamBind.X86_64.Event},
          QStreamBind.X86_64.ObservedStep b m x ev →
          QStreamBind.X86_64.ObservedStep b m y ev2 → x = y := by
        intro m x y ev ev2 l r
        cases l with
        | exec _ _ f =>
          cases r with
          | exec _ _ g => exact congrArg (fun k => X86.step k m) (Option.some.inj (f.symm.trans g))
      cases eq first second
      exact ih rest
theorem pieceUnique {k : Block} {x : Cpu}
    (h : Piece r b s q x t k) (g : Piece r b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | lookup =>
    obtain ⟨_,_,_,_,det⟩ := Stream.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | cancel =>
    obtain ⟨_,_,_,det⟩ := StreamAbort.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | resolve => exact resolveUnique h.2.2 g.2.2
  | create =>
    obtain ⟨_,_,_,det⟩ := StreamNew.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | reject =>
    obtain ⟨_,_,_,_,det⟩ := QReset.X86_64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | bind => exact bindUnique h.2.2 g.2.2
theorem chainUnique {ks : List Block} {x : Cpu}
    (h : Chain r b s q x t ks) (g : Chain r b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d

theorem streamBound (base : Word) (s : Cpu) (g : Stream.Geometry) :
    (Stream.X86_64.trace base s g).length ≤ 48 := by
  simp only [Stream.X86_64.trace,Stream.X86_64.setupTrace,Stream.X86_64.leafTrace,
    Slot.X86_64.trace,Slot.X86_64.path,List.length_append,List.length_map,List.length_range]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,  Slot.X86_64.beforeRange,Slot.X86_64.epilogue,Slot.X86_64.indexed,Slot.X86_64.matched] <;> decide

theorem boundPiece (_e : Boundary r b s q) {k : Block} (h : Piece r b s q t u k) : WithinBudget b q t k := by
  cases k with
  | code => exact Nat.le_refl _
  | lookup => exact streamBound _ _ _
  | cancel =>
    obtain ⟨_,_,lim,_⟩ := StreamAbort.X86_64.equal.termination _ _ _ _ h.2.1
    exact lim
  | resolve =>
    simp only [WithinBudget,budget,QConnOf.X86_64.callTrace,List.length_map,Nat.le_refl]
  | create =>
    obtain ⟨_,_,lim,_⟩ := StreamNew.X86_64.equal.termination _ _ _ _ h.2.1
    exact lim
  | reject =>
    simp only [WithinBudget,budget,QReset.X86_64.trace_length h.2.1]
    split <;> decide
  | bind =>
    simp only [WithinBudget,budget,QStreamBind.X86_64.callTrace,List.length_map,Nat.le_refl]

theorem boundChain (e : Boundary r b s q) {ks : List Block} (h : Chain r b s q t u ks) :
    Bounded r b s q t u ks (ks.map (budget q)).sum := by
  induction ks generalizing t with
  | nil => exact ⟨h,rfl⟩
  | cons k ks ih =>
    obtain ⟨v,p,d⟩ := h
    exact ⟨v,_,p,boundPiece e p,ih d,by simp⟩

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.QOpened.X86_64
