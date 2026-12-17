import Proofs.StreamResetARM64Equal
import Proofs.MuxEndFrameARM64Segments
import Proofs.MuxEndFrameReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.MuxEndFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩




theorem loaded (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))


theorem initial (s : State) (q : Request) : Stable (owned s q) s.mem s.mem :=
  Stable.refl _ _

theorem frameWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 16)
    (ha : Contains (frame s+word i) 8 a) : localBytes s a := subrange i h ha

theorem paired (s : State) : Stable (localBytes s) s.mem (pair s) :=
  ((Stable.refl _ _).word (fun _ h => frameWord s 0 (by decide) (by simpa [word,HeapFree.word] using h))).word
    (fun _ h => frameWord s 8 (by decide) h)

theorem stored (s : State) (q : Request) : Stable (owned s q) s.mem (pair s) :=
  StreamReset.ARM64.widen (paired s) (fun _ h => .inl h)


theorem snapshot (e : CallBoundary b s q) :
    (pair s).read64 (arg s+176) = word q.connection :=
  ((paired s).read64 (fun i hi a => e.fieldApart _ (.inl a) _ (.inl rfl) ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.connection

theorem saved (e : CallBoundary b s q) (p : Word)
    (field : p = arg s+184 ∨ p = conn (ptr s) q+1480 ∨ p = arg s)
    (h : s.mem.canRead p 8 = true) {x : Word} (value : s.mem.read64 p = x) :
    (pending s q).canRead p 8 = true ∧ (pending s q).read64 p = x := by
  have st : Stable (fun a => localBytes s a ∨ Contains (conn (ptr s) q+1464) 8 a) s.mem (pending s q) :=
    (StreamReset.ARM64.widen (paired s) (fun _ h => Or.inl h :
      ∀ a, localBytes s a → localBytes s a ∨ Contains (conn (ptr s) q+1464) 8 a)).word (fun _ h => .inr h)
  exact ⟨st.2.1 _ _ h, (st.read64
    (fun i hi a => e.fieldApart _ a p (.inr field) ⟨⟨i,hi⟩,rfl⟩)).trans value⟩

theorem inState (s : State) {a : Word} {k : Nat} (h : k + 8 ≤ q.extent)
    (ha : Contains (ptr s + word k) 8 a) : owned s q a :=
  .inr (.inr (.inl (subrange k h ha)))

theorem changes (e : CallBoundary b s q) : Stable (owned s q) s.mem (pending s q) := by
  refine (stored s q).word (p:=conn (ptr s) q+1464) (v:= -1) ?_
  intro a ha
  apply inState s (k:=q.connection + 1464) (by have := e.valid.bound; omega)
  simpa [conn,word,BitVec.ofNat_add,BitVec.add_assoc] using ha

end Libp2p.MuxEndFrame.ARM64
