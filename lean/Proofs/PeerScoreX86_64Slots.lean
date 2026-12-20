import Proofs.PeerScoreX86_64Headers
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 28000000

theorem linkWriteSame (e : Boundary rights c s) (h : Same c s m) (v : Word) :
    Same c s (poke m (c.frame-8) v) :=
  PeerEvict.X86_64.Stable.word h (fun b hb => .inl (e.privateLink b hb))

theorem linkOther (e : Boundary rights c s) (m : Mem) (v : Word) (w : c.localWord x) :
    peek (poke m (c.frame-8) v) x = peek m x := by
  have h := PeerEvict.X86_64.Stable.word (P := covers (c.frame-8) 8) (m := m)
    (n := m) (p := c.frame-8) (v := v) (fun _ _ => rfl) (fun _ h => h)
  exact h.read (fun b hb => e.splitStack b (c.within w b hb))

theorem Saved.link (e : Boundary rights c s) (h : Slots c s m) (v : Word) :
    Slots c s (poke m (c.frame-8) v) := by
  intro j hj
  rw [linkOther e _ _ (c.localAt (144-8*j) (by omega) (by omega))]
  exact h j hj

theorem slotOther (e : Boundary rights c s) {a b : Nat} (ha : a < 152) (aa : a % 8 = 0)
    (hb : b < 152) (ab : b % 8 = 0) (ne : a ≠ b) (m : Mem) (v : Word) :
    peek (poke m (c.frame+word a) v) (c.frame+word b) = peek m (c.frame+word b) := by
  apply savedWord e _ _ _ _ (c.localAt a ha aa) (c.localAt b hb ab)
  by_cases lt : b < a
  · exact c.apartAt lt ha
  exact Ne.symm (c.apartAt (by omega) hb)


end Libp2p.PeerScore.X86_64
