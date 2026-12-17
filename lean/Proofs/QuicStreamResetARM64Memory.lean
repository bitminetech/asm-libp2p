import Proofs.StreamResetARM64Equal
import Proofs.QuicStreamResetARM64Segments
import Proofs.QuicStreamResetReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.QuicStreamReset.ARM64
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


theorem saved (e : CallBoundary b s q) (p : Word) (field :
    p = ptr s+1320 ∨ p = arg s+184 ∨ p = arg s+192 ∨
      p = arg s+200 ∨ p = arg s+208 ∨ p = arg s+176 ∨
      p = ptr s+1504 ∨ p = atList (ptr s) q ∨ p = atList (ptr s) q+16) (h : s.mem.canRead p 8 = true) {x : Word} (value : s.mem.read64 p = x) :
    (pair s).canRead p 8 = true ∧ (pair s).read64 p = x :=
  ⟨(paired s).2.1 _ _ h, ((paired s).read64
    (fun i hi a => e.fieldApart _ a p field ⟨⟨i,hi⟩,rfl⟩)).trans value⟩

theorem inState (s : State) {a : Word} {k : Nat} (h : k + 8 ≤ q.extent)
    (ha : Contains (ptr s + word k) 8 a) : owned s q a :=
  .inr (.inr (.inl (subrange k h ha)))

theorem eventWrites (e : CallBoundary b s q) (hit : matched q) (fit : ¬space q < 56) :
    ((pair s)).canWrite (atList (ptr s) q+16) 8 = true ∧
    HasImage b (Memory.write64 (pair s) (atList (ptr s) q+16) (used q+32)) ∧
    ((Memory.write64 (pair s) (atList (ptr s) q+16) (used q+32))).canWrite (dest (ptr s) q) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (pair s) (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) ∧
    ((Memory.write64 (Memory.write64 (pair s) (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32))).canWrite (dest (ptr s) q+8) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) (dest (ptr s) q+8) (6)) ∧
    ((Memory.write64 (Memory.write64 (Memory.write64 (pair s) (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) (dest (ptr s) q+8) (6))).canWrite (dest (ptr s) q+16) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) (dest (ptr s) q+8) (6)) (dest (ptr s) q+16) (q.event.stream)) ∧
    ((Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) (dest (ptr s) q+8) (6)) (dest (ptr s) q+16) (q.event.stream))).canWrite (dest (ptr s) q+24) 8 = true ∧
    HasImage b (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (pair s) (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) (dest (ptr s) q+8) (6)) (dest (ptr s) q+16) (q.event.stream)) (dest (ptr s) q+24) (0)) ∧
    Stable (owned s q) s.mem (enqueue Memory.write64 (ptr s) q (pair s)) := by
  have bound := e.valid.bound
  have enough : (used q).toNat+56 ≤ q.event.header.size.toNat := by
    have h : 24 + (used q).toNat ≤ q.event.header.size.toNat := e.valid.capacity.2.1
    unfold space at fit
    bv_omega
  have st0 := stored s q
  have st1 := st0.word (p:=(atList (ptr s) q+16)) (v:=(used q+32)) (fun _ h => by
    apply inState s (k:=q.events.toNat + 16) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st2 := st1.word (p:=(dest (ptr s) q)) (v:=(32)) (fun _ h => by
    apply inState s (k:=q.events.toNat + (used q).toNat + 24 + 0) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st3 := st2.word (p:=(dest (ptr s) q+8)) (v:=(6)) (fun _ h => by
    apply inState s (k:=q.events.toNat + (used q).toNat + 24 + 8) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st4 := st3.word (p:=(dest (ptr s) q+16)) (v:=(q.event.stream)) (fun _ h => by
    apply inState s (k:=q.events.toNat + (used q).toNat + 24 + 16) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st5 := st4.word (p:=(dest (ptr s) q+24)) (v:=(0)) (fun _ h => by
    apply inState s (k:=q.events.toNat + (used q).toNat + 24 + 24) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  exact ⟨(st0.2.2.1 _ _).trans (e.w0 hit fit),
    loaded e st1,
    (st1.2.2.1 _ _).trans (e.w1 hit fit),
    loaded e st2,
    (st2.2.2.1 _ _).trans (e.w2 hit fit),
    loaded e st3,
    (st3.2.2.1 _ _).trans (e.w3 hit fit),
    loaded e st4,
    (st4.2.2.1 _ _).trans (e.w4 hit fit),
    loaded e st5,
    st5⟩

end Libp2p.QuicStreamReset.ARM64
