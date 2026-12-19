import Proofs.RandomBelowX86_64Equal
import Models.ShuffleX86_64Loop
namespace Libp2p.Shuffle.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64 platformState savedReg sha256_data_within)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {b : Val} {d r f : Relocation} {s u v t : Cpu}


theorem Segment.lower {q i n} (h : Segment b d q i s n t) : i ≤ n := by
  induction h with
  | start => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le.step ih

theorem Segment.unique {q i n} (h : Segment b d q i s n t) (g : Segment b d q i s n u) :
    t = u := by
  induction h generalizing u with
  | start =>
    cases g with
    | start => rfl
    | snoc prev _ => have := prev.lower; omega
  | snoc prev _ ih =>
    cases g with
    | start => have := prev.lower; omega
    | snoc first _ => rw [ih first]



theorem Draw.unique (h : Draw b d r f s t)
    (k : Draw b d r f s v) : t = v := by
  obtain ⟨_,_,left⟩ := h
  obtain ⟨_,_,right⟩ := k
  exact (left.unique right).2.2

theorem Loop.unique {count ps} {x : Cpu}
    (h : Loop b d r f x count ps s t)
    (k : Loop b d r f x count ps s v) : t = v := by
  induction h generalizing v with
  | stop _ ran =>
    cases k with
    | stop _ other => exact ran.unique other
  | step _ _ first _ call _ pair _ ih =>
    cases k with
    | step _ _ first' _ call' _ pair' rest =>
      obtain rfl := first.unique first'
      obtain rfl := call.unique call'
      obtain rfl := pair.unique pair'
      exact ih rest

theorem Run.unique (h : Run b d r f s t) (k : Run b d r f s v) :
    t = v := by
  obtain ⟨_,_,pre,body,post⟩ := h
  obtain ⟨_,_,pre',body',post'⟩ := k
  obtain rfl := pre.unique pre'
  obtain rfl := body.unique body'
  exact post.unique post'

end Libp2p.Shuffle.X86_64
