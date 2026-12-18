import Proofs.MplexHeaderX86_64Equal
import Proofs.ChunkTakeX86_64Equal
import Proofs.MplexEmitCompose
import Models.MplexEmitX86_64Calls
namespace Libp2p.MplexEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

attribute [local instance] placement

theorem segment_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

private theorem separate {b : Val} {s : Cpu} {i j : Instr}
    (h : MplexHeader.X86_64.fetch b s = some i)
    (g : VarintPut.X86_64.fetch (MplexHeader.X86_64.writer b) s = some j) : False := by
  unfold MplexHeader.X86_64.fetch at h
  unfold VarintPut.X86_64.fetch at g
  dsimp only at h g
  have p : (s.rip - b).toNat ∈ MplexHeader.X86_64.offsets := by
    apply Classical.byContradiction
    intro absent
    rw [if_neg absent] at h
    cases h
  have q : (s.rip - MplexHeader.X86_64.writer b).toNat ∈ VarintPut.X86_64.offsets := by
    apply Classical.byContradiction
    intro absent
    rw [if_neg absent] at g
    cases g
  have a : (s.rip-b).toNat ≤ 44 := by
    have all : ∀ k ∈ MplexHeader.X86_64.offsets, k ≤ 44 := by decide +kernel
    exact all _ p
  have d : (s.rip-MplexHeader.X86_64.writer b).toNat ≤ 67 := by
    have all : ∀ k ∈ VarintPut.X86_64.offsets, k ≤ 67 := by decide +kernel
    exact all _ q
  have offset : s.rip-MplexHeader.X86_64.writer b = (s.rip-b)+41056 := by
    change s.rip-(b + (-41056)) = _
    simp [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [offset,BitVec.toNat_add] at d
  change ((s.rip-b).toNat+41056)%2^64 ≤ 67 at d
  omega

private theorem sameStep {b : Val} {s t u : Cpu} {e : Observation}
    (h : MplexHeader.X86_64.Step b s e t) (g : MplexHeader.X86_64.Step b s e u) : t = u := by
  suffices ∀ {ev}, MplexHeader.X86_64.Step b s ev u → t = u by exact this g
  intro ev other
  cases h with
  | localStep _ f =>
    cases other with
    | localStep _ k =>
      rw [f.2.2,k.2.2,Option.some.inj (f.2.1.symm.trans k.2.1)]
    | writerStep _ k _ => exact False.elim (separate f.2.1 k)
  | writerStep _ f _ =>
    cases other with
    | localStep _ k => exact False.elim (separate k.2.1 f)
    | writerStep _ k _ => rw [Option.some.inj (f.symm.trans k)]

private theorem sameHeader {b : Word} {s t u : Cpu} {xs : List Observation}
    (h : MplexHeader.X86_64.Retires b s xs t)
    (g : MplexHeader.X86_64.Retires b s xs u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | cpu step _ ih =>
    cases g with
    | cpu other rest =>
      cases sameStep step other
      exact ih rest

theorem childUnique {r : Rights} {v : Invocation} {s t u : Cpu}
    (a : Child r v s t) (d : Child r v s u) : t = u := by
  obtain ⟨_,_,entry,run⟩ := a
  obtain ⟨_,_,_,other⟩ := d
  unfold Loaded at entry
  unfold CallRun at run other
  cases eq : v.job <;> rw [eq] at entry run other
  · exact sameHeader run other
  · obtain ⟨t₀,_,_,_,only⟩ := ChunkTake.X86_64.equal.termination _ _ _ _ entry
    exact (only _ run).trans (only _ other).symm

theorem pieceUnique {r : Rights} {b stack : Word} {a : Addresses} {q : Request}
    (e : Edge) (s t u : Cpu) (h : Piece r b stack a q e s t)
    (k : Piece r b stack a q e s u) : t = u := by
  obtain ⟨x,before,after⟩ := h
  obtain ⟨y,prior,post⟩ := k
  cases segment_unique before prior rfl
  cases h : e.job q <;> rw [h] at after post
  · exact Eq.trans (Eq.symm after) post
  · exact childUnique after post

theorem pathUnique {r : Rights} {b stack : Word} {a : Addresses} {q : Request} {es : List Edge}
    {s t u : Cpu} (h : Chain (Piece r b stack a q) s t es)
    (k : Chain (Piece r b stack a q) s u es) : t = u :=
  deterministic h k fun e _ => pieceUnique e

end Libp2p.MplexEmit.X86_64
