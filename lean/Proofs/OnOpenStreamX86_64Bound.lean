import Requirements.OnOpenStreamX86_64Equal
import Proofs.OnOpenStreamX86_64Verified

namespace Libp2p.OnOpenStream.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request}


local instance boundPlacement : Peer.X86_64.Placement := peerPlacement
private theorem copyUnique {pc stop : Val} {is : List Copy.X86_64.Site}
    {xs ys : List Observation} (h : Copy.X86_64.Observed pc stop is xs s t)
    (g : Copy.X86_64.Observed pc stop is ys s u) : t = u := by
  induction h generalizing u ys with
  | done => cases g; rfl
  | next _ _ _ _ _ ih => cases g with | next _ _ _ _ z => exact ih z

theorem pieceUnique {k : Block} {x : Cpu}
    (h : Piece r b s q x t k) (g : Piece r b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | lookup =>
    obtain ⟨_,_,_,_,det⟩ := Peer.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | allocate =>
    obtain ⟨_,_,_,det⟩ := HeapAlloc.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | copy => exact copyUnique h.2.2.2 g.2.2.2
  | attempt =>
    obtain ⟨_,_,_,l⟩ := h
    obtain ⟨_,_,_,r⟩ := g
    exact StreamOpen.X86_64.chainUnique l r
  | notify =>
    obtain ⟨_,_,en,l⟩ := h
    obtain ⟨_,_,_,r⟩ := g
    obtain ⟨_,_,_,det,_⟩ := ActionReserve.X86_64.equal.termination _ _ _ _ en
    exact (det _ _ l).1.trans (det _ _ r).1.symm

theorem chainUnique {ks : List Block} {x : Cpu}
    (h : Chain r b s q x t ks) (g : Chain r b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d

theorem peerBound (base : Word) (s : Cpu) (g : Peer.Geometry) :
    (Peer.X86_64.trace base s g).length ≤ 48 := by
  simp only [Peer.X86_64.trace,Peer.X86_64.setupTrace,Peer.X86_64.leafTrace,Peer.X86_64.returnTrace,
    Slot.X86_64.trace,Slot.X86_64.path,List.length_append,List.length_map,List.length_range]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,  Slot.X86_64.beforeRange,Slot.X86_64.epilogue,Slot.X86_64.indexed,Slot.X86_64.matched] <;> decide

theorem boundPiece (e : Boundary r b s q) {k : Block} (h : Piece r b s q t u k) : WithinBudget r b q t u k := by
  cases k with
  | code => exact Nat.le_refl _
  | lookup => exact peerBound _ _ _
  | allocate =>
    obtain ⟨_,_,bound,_⟩ := HeapAlloc.X86_64.equal.termination _ _ _ _ h.2.1
    exact bound
  | copy =>
    obtain ⟨ready,args,en,_⟩ := h
    obtain ⟨_,_,_,_,bound⟩ := Copy.X86_64.equal.termination _ _ _ _ en
    have count := congrArg Copy.Job.count (jobRead e ready.1 args.1.state args.1.mem)
    change (Copy.X86_64.readJob t).count.toNat = bytes q at count
    rw [count] at bound
    exact bound
  | attempt =>
    obtain ⟨_,_,_,run⟩ := h
    exact StreamOpen.X86_64.boundChain run
  | notify =>
    obtain ⟨_,_,en,_⟩ := h
    obtain ⟨_,_,bound,_⟩ := ActionReserve.X86_64.equal.termination _ _ _ _ en
    exact bound

theorem boundChain (e : Boundary r b s q) {ks : List Block} (h : Chain r b s q t u ks) :
    Bounded r b s q t u ks (ks.map (budget q)).sum := by
  induction ks generalizing t with
  | nil => exact ⟨h,rfl⟩
  | cons k ks ih =>
    obtain ⟨v,p,d⟩ := h
    exact ⟨v,_,p,boundPiece e p,ih d,by simp⟩

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.OnOpenStream.X86_64
