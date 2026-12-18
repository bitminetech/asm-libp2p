import Requirements.OnOpenStreamARM64Equal
import Proofs.OnOpenStreamARM64Verified

namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

variable {b : Word} {s t u : State} {q : Request}


local instance boundPlacement : Peer.ARM64.Placement := peerPlacement

private theorem copyUnique {trail more : List Copy.ARM64.Event}
    (h : Copy.ARM64.Observed b trail s t)
    (g : Copy.ARM64.Observed b more s u) (len : trail.length = more.length) : t = u := by
  induction h generalizing u more with
  | done => cases g <;> first | rfl | simp at len
  | step first _ ih =>
    cases g with
    | done => simp at len
    | step second rest =>
      have eq : ∀ {m x y : State} {i j : Fin 46},
          Copy.ARM64.StepAt (Copy.ARM64.program b) b i m x →
          Copy.ARM64.StepAt (Copy.ARM64.program b) b j m y → x = y := by
        intro m x y i j l r
        cases l with
        | exec _ _ f =>
          cases r with
          | exec _ _ g => exact congrArg (fun k => (Copy.ARM64.program b).evalInst k m) (Option.some.inj (f.symm.trans g))
      cases eq first second
      exact ih rest (by simpa using len)

private theorem notifyUnique {trail : List ShellEvent.ARM64.Observation}
    (h : ShellEvent.ARM64.ObservedRun b s trail t)
    (g : ShellEvent.ARM64.ObservedRun b s trail u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next first _ ih =>
    cases g with
    | next second rest =>
      have eq : ∀ {m x y : State} {i j : ShellEvent.ARM64.Observation},
          ShellEvent.ARM64.ObservedStep b m i x →
          ShellEvent.ARM64.ObservedStep b m j y → x = y := by
        intro m x y i j l r
        cases l with
        | retire _ _ f _ =>
          cases r with
          | retire _ _ g _ => exact congrArg (fun k => (ShellEvent.ARM64.program b).evalInst k m) (Option.some.inj (f.symm.trans g))
      cases eq first second
      exact ih rest
theorem pieceUnique {k : Block} {x : State}
    (h : Piece b s q x t k) (g : Piece b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | lookup =>
    obtain ⟨_,_,_,_,det⟩ := Peer.ARM64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | allocate =>
    obtain ⟨_,_,_,det⟩ := HeapAlloc.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | copy => exact copyUnique h.2.2.2 g.2.2.2 rfl
  | attempt =>
    obtain ⟨_,_,_,l⟩ := h
    obtain ⟨_,_,_,r⟩ := g
    exact StreamOpen.ARM64.chainUnique l r
  | notify =>
    obtain ⟨_,_,en,l⟩ := h
    obtain ⟨_,_,_,r⟩ := g
    exact notifyUnique l r

theorem chainUnique {ks : List Block} {x : State}
    (h : Chain b s q x t ks) (g : Chain b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d

theorem peerBound (base : Word) (s : State) (g : Peer.Geometry) :
    (Peer.ARM64.fullTrace base s g).length ≤ 48 := by
  simp only [Peer.ARM64.fullTrace,Peer.ARM64.setupTrace,Peer.ARM64.leafTrace,Peer.ARM64.returnTrace,
    Peer.ARM64.leafPath,List.length_append,List.length_map,List.length_range]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,  Slot.ARM64.beforeRange,Slot.ARM64.epilogue,Slot.ARM64.inRange,Slot.ARM64.generationMatches] <;> decide

theorem boundPiece (e : CallBoundary b s q) {k : Block} (h : Piece b s q t u k) : WithinBudget b q t u k := by
  cases k with
  | code => exact Nat.le_refl _
  | lookup => exact peerBound _ _ _
  | allocate =>
    obtain ⟨_,_,bound,_⟩ := HeapAlloc.ARM64.equal.termination _ _ _ h.2.1
    exact bound
  | copy =>
    obtain ⟨ready,args,en,_⟩ := h
    obtain ⟨_,_,_,_,bound⟩ := Copy.ARM64.equal.termination _ _ _ _ en
    have count := congrArg Copy.Job.count (jobRead e ready.1 args.1.state args.1.mem)
    change (Copy.ARM64.readJob t).count.toNat = bytes q at count
    rw [count] at bound
    exact bound
  | attempt =>
    obtain ⟨_,_,_,run⟩ := h
    exact StreamOpen.ARM64.boundChain run
  | notify =>
    obtain ⟨_,_,en,_⟩ := h
    obtain ⟨_,_,bound,_⟩ := ActionReserve.ARM64.equal.termination _ _ _ en
    exact bound

theorem boundChain (e : CallBoundary b s q) {ks : List Block} (h : Chain b s q t u ks) :
    Bounded b s q t u ks (ks.map (budget q)).sum := by
  induction ks generalizing t with
  | nil => exact ⟨h,rfl⟩
  | cons k ks ih =>
    obtain ⟨v,p,d⟩ := h
    exact ⟨v,_,p,boundPiece e p,ih d,by simp⟩

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.OnOpenStream.ARM64
