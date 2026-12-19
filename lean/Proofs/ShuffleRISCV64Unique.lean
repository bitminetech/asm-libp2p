import Proofs.RandomBelowRISCV64Equal
import Models.ShuffleRISCV64Loop
noncomputable section
namespace Libp2p.Shuffle.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d r f : Relocation} {s t : CPU} {m n : Machine}


set_option maxRecDepth 16000
set_option maxHeartbeats 1250000

theorem Segment.lower {q i k} (h : Segment b d q i s m k t n) : i ≤ k := by
  induction h with
  | start => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le.step ih

theorem Segment.unique {q i k u a} (h : Segment b d q i s m k t n)
    (g : Segment b d q i s m k u a) : t = u ∧ n = a := by
  induction h generalizing u a with
  | start =>
    cases g with
    | start => exact ⟨rfl,rfl⟩
    | snoc prev _ => have := prev.lower; omega
  | snoc prev f ih =>
    cases g with
    | start => have := prev.lower; omega
    | snoc first p =>
      obtain ⟨rfl,rfl⟩ := ih first
      exact ⟨rfl,(EStateM.Result.ok.inj (f.step.symm.trans p.step)).2⟩

variable {u v : CPU} {a c : Machine}


theorem Draw.unique (h : Draw b d r f s m t n)
    (k : Draw b d r f s m v c) : t = v ∧ n = c := by
  obtain ⟨_,_,_,_,left⟩ := h
  obtain ⟨_,_,_,_,right⟩ := k
  exact (left.unique right).2.2.2.2

theorem Loop.unique {count ps} {x : CPU}
    (h : Loop b d r f x count ps s m t n)
    (k : Loop b d r f x count ps s m v c) : t = v ∧ n = c := by
  induction h generalizing v c with
  | stop _ ran =>
    cases k with
    | stop _ other => exact ran.unique other
  | step _ _ first _ call _ pair _ ih =>
    cases k with
    | step _ _ first' _ call' _ pair' rest =>
      obtain ⟨rfl,rfl⟩ := first.unique first'
      obtain ⟨rfl,rfl⟩ := call.unique call'
      obtain ⟨rfl,rfl⟩ := pair.unique pair'
      exact ih rest

theorem Run.unique (h : Run b d r f s m t n) (k : Run b d r f s m v c) :
    t = v ∧ n = c := by
  obtain ⟨_,_,_,_,pre,body,post⟩ := h
  obtain ⟨_,_,_,_,pre',body',post'⟩ := k
  obtain ⟨rfl,rfl⟩ := pre.unique pre'
  obtain ⟨rfl,rfl⟩ := body.unique body'
  exact post.unique post'

end Libp2p.Shuffle.RISCV64
