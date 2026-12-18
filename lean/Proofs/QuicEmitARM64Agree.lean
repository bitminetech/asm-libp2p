import Models.QuicEmitARM64Memory
import Proofs.QuicEmitMemory
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

variable {P : Word → Prop} {m n : Memory}

theorem Agree.refl (P : Word → Prop) (m : Memory) : Agree P m m :=
  fun _ _ => rfl

theorem Agree.chain {o : Memory} (h : Agree P m n) (g : Agree P n o) :
    Agree P m o := fun x hx => (g x hx).trans (h x hx)

theorem Agree.byte (h : Agree P m n) (b : Word) (v : BitVec 8) :
    Agree P (Memory.write8 m b v) (Memory.write8 n b v) := by
  intro x hx
  by_cases equal : x = b
  · subst x
    simp only [Memory.write8,Memory.rawPerm,h b hx]
  · simp only [Memory.write8,if_neg equal,h x hx]

theorem Agree.word (h : Agree P m n) (b v : Word) :
    Agree P (Memory.write64 m b v) (Memory.write64 n b v) := by
  unfold Memory.write64
  repeat' apply Agree.byte
  exact h

theorem Agree.publish (h : Agree P m n) (a : Addresses) (x : Word) (r : QEvent.Reservation) :
    Agree P (QuicEmit.publish (writer a) x r m) (QuicEmit.publish (writer a) x r n) :=
  publish_congr (writer a) (fun hh => hh.word) h x r

theorem Agree.consume {u : Memory} (a : Addresses) (d : Word) (t : ChunkTake.Request)
    (h : Agree P m u)
    (bytes : ∀ i < (ChunkTake.count t).toNat,
      Memory.read8 m (ChunkTake.source a.state t + QuicEmit.word i) =
      Memory.read8 n (ChunkTake.source a.state t + QuicEmit.word i))
    (marshal : Memory → Memory) (scratch : ∀ {x y}, Agree P x y → Agree P x (marshal y)) :
    Agree P ((writer a).consume m d t)
      (ChunkTake.reference (Memory.read8 n) Memory.write8 Memory.write64 marshal a.state a.args d t u) :=
  consume_congr (fun hh => hh.byte) (fun hh => hh.word) h a.state a.args d t _ _ bytes marshal scratch

end Libp2p.QuicEmit.ARM64
