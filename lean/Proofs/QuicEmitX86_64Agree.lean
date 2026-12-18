import Models.QuicEmitX86_64Memory
import Proofs.QuicEmitMemory
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

variable {P : Word → Prop} {m n : Mem}

theorem Agree.refl (P : Word → Prop) (m : Mem) : Agree P m m :=
  fun _ _ => rfl

theorem Agree.chain {o : Mem} (h : Agree P m n) (g : Agree P n o) :
    Agree P m o := fun x hx => (g x hx).trans (h x hx)

theorem Agree.byte (h : Agree P m n) (b : Word) (v : BitVec 8) :
    Agree P (Mem.write m b v) (Mem.write n b v) := by
  intro x hx
  by_cases eq : x = b
  · subst x; simp
  · rw [Mem.read_write_ne _ _ _ _ eq,Mem.read_write_ne _ _ _ _ eq,h _ hx]

theorem Agree.word (h : Agree P m n) (b v : Word) :
    Agree P (write m b v) (write n b v) := by
  simp only [write,Mem.writeSize,Size.bytes,Mem.writeN]
  repeat' apply Agree.byte
  exact h

theorem Agree.publish (h : Agree P m n) (a : Addresses) (x : Word) (r : QEvent.Reservation) :
    Agree P (QuicEmit.publish (writer a) x r m) (QuicEmit.publish (writer a) x r n) :=
  publish_congr (writer a) (fun hh => hh.word) h x r

theorem Agree.consume {u : Mem} (a : Addresses) (d : Word) (t : ChunkTake.Request)
    (h : Agree P m u)
    (bytes : ∀ i < (ChunkTake.count t).toNat,
      Mem.read m (ChunkTake.source a.state t + QuicEmit.word i) =
      Mem.read n (ChunkTake.source a.state t + QuicEmit.word i))
    (marshal : Mem → Mem) (scratch : ∀ {x y}, Agree P x y → Agree P x (marshal y)) :
    Agree P ((writer a).consume m d t)
      (ChunkTake.reference (Mem.read n) Mem.write write marshal a.state a.args d t u) :=
  consume_congr (fun hh => hh.byte) (fun hh => hh.word) h a.state a.args d t _ _ bytes marshal scratch

end Libp2p.QuicEmit.X86_64
