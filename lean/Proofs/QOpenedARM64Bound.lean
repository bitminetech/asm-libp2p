import Requirements.QOpenedARM64Equal
import Proofs.QOpenedARM64Verified

namespace Libp2p.QOpened.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

variable {b : Word} {s t u : State} {q : Request}


local instance boundPlacement : Stream.ARM64.Placement := streamPlacement


private theorem resolveUnique {es : List QConnOf.ARM64.Access}
    (h : QConnOf.ARM64.Retires (QConnOf.ARM64.program b) es s t) (g : QConnOf.ARM64.Retires (QConnOf.ARM64.program b) es s u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next first _ ih =>
    cases g with
    | next second rest =>
      have eq : ∀ {m x y : State} {ev ev2 : QConnOf.ARM64.Access},
          QConnOf.ARM64.ObservedStep (QConnOf.ARM64.program b) m x ev →
          QConnOf.ARM64.ObservedStep (QConnOf.ARM64.program b) m y ev2 → x = y := by
        intro m x y ev ev2 l r
        cases l with
        | exec _ f _ _ =>
          cases r with
          | exec _ g _ _ => exact congrArg (fun k => (QConnOf.ARM64.program b).evalInst k m) (Option.some.inj (f.symm.trans g))
      cases eq first second
      exact ih rest

private theorem bindUnique {es : List QStreamBind.ARM64.Access}
    (h : QStreamBind.ARM64.Retires (QStreamBind.ARM64.program b) es s t) (g : QStreamBind.ARM64.Retires (QStreamBind.ARM64.program b) es s u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next first _ ih =>
    cases g with
    | next second rest =>
      have eq : ∀ {m x y : State} {ev ev2 : QStreamBind.ARM64.Access},
          QStreamBind.ARM64.ObservedStep (QStreamBind.ARM64.program b) m x ev →
          QStreamBind.ARM64.ObservedStep (QStreamBind.ARM64.program b) m y ev2 → x = y := by
        intro m x y ev ev2 l r
        cases l with
        | exec _ f _ _ =>
          cases r with
          | exec _ g _ _ => exact congrArg (fun k => (QStreamBind.ARM64.program b).evalInst k m) (Option.some.inj (f.symm.trans g))
      cases eq first second
      exact ih rest
theorem pieceUnique {k : Block} {x : State}
    (h : Piece b s q x t k) (g : Piece b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | lookup =>
    obtain ⟨_,_,_,_,det⟩ := Stream.ARM64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | cancel =>
    obtain ⟨_,_,_,det⟩ := StreamAbort.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | resolve => exact resolveUnique h.2.2 g.2.2
  | create =>
    obtain ⟨_,_,_,det⟩ := StreamNew.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | reject =>
    obtain ⟨_,_,_,_,det⟩ := QReset.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | bind => exact bindUnique h.2.2 g.2.2
theorem chainUnique {ks : List Block} {x : State}
    (h : Chain b s q x t ks) (g : Chain b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d

theorem streamBound (base : Word) (s : State) (g : Stream.Geometry) :
    (Stream.ARM64.fullTrace base s g).length ≤ 48 := by
  simp only [Stream.ARM64.fullTrace,Stream.ARM64.setupTrace,Stream.ARM64.leafTrace,Stream.ARM64.returnTrace,
    Stream.ARM64.leafPath,List.length_append,List.length_map,List.length_range]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,  Slot.ARM64.beforeRange,Slot.ARM64.epilogue,Slot.ARM64.inRange,Slot.ARM64.generationMatches] <;> decide

theorem boundPiece (_e : CallBoundary b s q) {k : Block} (h : Piece b s q t u k) : WithinBudget b q t k := by
  cases k with
  | code => exact Nat.le_refl _
  | lookup => exact streamBound _ _ _
  | cancel =>
    obtain ⟨_,_,lim,_⟩ := StreamAbort.ARM64.equal.termination _ _ _ h.2.1
    exact lim
  | resolve =>
    simp only [WithinBudget,budget,QConnOf.ARM64.callTrace,List.length_map,Nat.le_refl]
  | create =>
    obtain ⟨_,_,lim,_⟩ := StreamNew.ARM64.equal.termination _ _ _ h.2.1
    exact lim
  | reject =>
    simp only [WithinBudget,budget,QReset.ARM64.trace_length h.2.1]
    split <;> decide
  | bind =>
    simp only [WithinBudget,budget,QStreamBind.ARM64.callTrace,List.length_map,Nat.le_refl]

theorem boundChain (e : CallBoundary b s q) {ks : List Block} (h : Chain b s q t u ks) :
    Bounded b s q t u ks (ks.map (budget q)).sum := by
  induction ks generalizing t with
  | nil => exact ⟨h,rfl⟩
  | cons k ks ih =>
    obtain ⟨v,p,d⟩ := h
    exact ⟨v,_,p,boundPiece e p,ih d,by simp⟩

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.QOpened.ARM64
