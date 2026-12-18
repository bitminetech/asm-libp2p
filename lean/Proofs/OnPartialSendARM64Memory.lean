import Proofs.StreamResetARM64Setup
import Proofs.GSSendPartialARM64Equal
import Proofs.TopicFindARM64Equal
import Proofs.OnPartialSendReference
import Proofs.OnPartialSendARM64Segments
import Models.OnPartialSendARM64Contract
namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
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


theorem frameWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 80)
    (ha : Contains (frame s+word i) 8 a) : localBytes s a := subrange i h ha

theorem paired (s : State) : Stable (localBytes s) s.mem (pair s) :=
  ((Stable.refl _ _).word (fun _ h => frameWord s 0 (by decide) (by simpa [word,HeapFree.word] using h))).word
    (fun _ h => frameWord s 8 (by decide) h)


theorem savedAll (s : State) : Stable (localBytes s) s.mem (saved s) :=
  ((paired s).word (fun _ h => frameWord s 16 (by decide) h)).word
    (fun _ h => frameWord s 24 (by decide) h)

theorem stagedAll (s : State) : Stable (localBytes s) s.mem (staged s) :=
  (savedAll s).word (fun _ h => frameWord s 32 (by decide) h)

theorem localImage (e : CallBoundary b s q) (h : Stable (localBytes s) s.mem m) : HasImage b m :=
  loaded e (widen h (fun _ h => .inl h))

def Rest (s : State) (q : Request) (a : Word) :=
  Contains (frame s+40) 40 a ∨ Contains (ptr s) q.key.extent a

theorem innerWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 40)
    (ha : Contains (frame s+word (40 + i)) 8 a) : Contains (frame s+40) 40 a := by
  unfold word at ha
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at ha
  exact subrange i h ha

theorem restOwned {a : Word} (h : Rest s q a) : owned s q a := by
  rcases h with h|h
  · exact .inl (subrange 40 (by decide) h)
  · exact .inr h

theorem allChanges (h : Stable (Rest s q) (staged s) m) : Stable (owned s q) s.mem m :=
  thenWrite (widen (stagedAll s) (fun _ d => .inl d)) (widen h (fun _ d => restOwned d))

theorem stackKeep (e : CallBoundary b s q) (h : Stable (Rest s q) (staged s) m)
    (i : Nat) (hi : i+8 ≤ 40) :
    m.read64 (frame s+word i) = (staged s).read64 (frame s+word i) := by
  apply h.read64
  intro j hj a
  have atFrame : localBytes s (frame s+word i+word j) :=
    frameWord s i (by omega) ⟨⟨j,hj⟩,rfl⟩
  have separate := e.stackApart _ atFrame
  rcases a with ⟨⟨k,hk⟩,eq⟩|h
  · change frame s+word i+word j = frame s+40+word k at eq
    unfold word at eq; bv_omega
  · exact separate h

theorem readLater {a : Word} (i j : Nat) (hi : i+8 ≤ j) (hj : j ≤ 72) (v : Word) :
    (m.write64 (a+word j) v).read64 (a+word i) = m.read64 (a+word i) := by
  have change : Stable (Contains (a+word j) 8) m (m.write64 (a+word j) v) :=
    (Stable.refl _ _).word (fun _ w => w)
  apply change.read64
  rintro k hk ⟨⟨l,hl⟩,eq⟩
  change a+word i+word k = a+word j+word l at eq
  unfold word at eq; bv_omega

theorem keep0 (e : CallBoundary b s q) (h : Stable (Rest s q) (staged s) m) :
    m.read64 (frame s) = s.readReg64 .x29 := by
  have eq := stackKeep e h 0 (by decide)
  have eq := eq.trans (readLater (a:=frame s) (m:=saved s) 0 32 (by decide) (by decide) (out s))
  have eq := eq.trans (readLater (a:=frame s) (m:=((pair s).write64 (frame s+16) (ptr s))) 0 24 (by decide) (by decide) (arg s))
  have eq := eq.trans (readLater (a:=frame s) (m:=(pair s)) 0 16 (by decide) (by decide) (ptr s))
  have eq := eq.trans (readLater (a:=frame s) (m:=(s.mem.write64 (frame s) (s.readReg64 .x29))) 0 8 (by decide) (by decide) (s.readReg64 .lr))
  have last := readWordWrite s.mem (frame s) (s.readReg64 .x29)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at eq
  exact eq.trans last

theorem keep8 (e : CallBoundary b s q) (h : Stable (Rest s q) (staged s) m) :
    m.read64 (frame s+8) = s.readReg64 .lr := by
  have eq := stackKeep e h 8 (by decide)
  have eq := eq.trans (readLater (a:=frame s) (m:=saved s) 8 32 (by decide) (by decide) (out s))
  have eq := eq.trans (readLater (a:=frame s) (m:=((pair s).write64 (frame s+16) (ptr s))) 8 24 (by decide) (by decide) (arg s))
  have eq := eq.trans (readLater (a:=frame s) (m:=(pair s)) 8 16 (by decide) (by decide) (ptr s))
  have last := readWordWrite (s.mem.write64 (frame s) (s.readReg64 .x29)) (frame s+8) (s.readReg64 .lr)
  exact eq.trans last

theorem keep16 (e : CallBoundary b s q) (h : Stable (Rest s q) (staged s) m) :
    m.read64 (frame s+16) = ptr s := by
  have eq := stackKeep e h 16 (by decide)
  have eq := eq.trans (readLater (a:=frame s) (m:=saved s) 16 32 (by decide) (by decide) (out s))
  have eq := eq.trans (readLater (a:=frame s) (m:=((pair s).write64 (frame s+16) (ptr s))) 16 24 (by decide) (by decide) (arg s))
  have last := readWordWrite (pair s) (frame s+16) (ptr s)
  exact eq.trans last

theorem keep24 (e : CallBoundary b s q) (h : Stable (Rest s q) (staged s) m) :
    m.read64 (frame s+24) = arg s := by
  have eq := stackKeep e h 24 (by decide)
  have eq := eq.trans (readLater (a:=frame s) (m:=saved s) 24 32 (by decide) (by decide) (out s))
  have last := readWordWrite ((pair s).write64 (frame s+16) (ptr s)) (frame s+24) (arg s)
  exact eq.trans last

theorem keep32 (e : CallBoundary b s q) (h : Stable (Rest s q) (staged s) m) :
    Memory.read64 m (frame s+32) = out s :=
  (stackKeep e h 32 (by decide)).trans (readWordWrite _ _ _)

structure Live (s t : State) (atPC : Word) : Prop where
  pc : t.pc = atPC
  running : t.status = .Running
  sp : t.sp = frame s
  fp : t.readReg64 .x29 = frame s
  env : ambient t = ambient {s with sp := frame s}
  regs : Kept s t


theorem readFixed (e : CallBoundary b s q) (i : Nat) (hi : i+8 ≤ q.key.extent)
    (h : Stable (localBytes s) s.mem m) :
    m.read64 (ptr s+word i) = s.mem.read64 (ptr s+word i) := by
  apply h.read64
  intro j hj inner
  exact (e.stackApart _ inner) (subrange i hi ⟨⟨j,hj⟩,rfl⟩)

theorem grantStack (e : CallBoundary b s q) (st : Stable (Rest s q) (staged s) m)
    (i : Nat) (hi : i+8 ≤ 80) :
    m.canRead (frame s+word i) 8 = true ∧ m.canWrite (frame s+word i) 8 = true :=
  ⟨(allChanges st).2.1 _ _ (e.stack i hi).1, ((allChanges st).2.2.1 _ _).trans (e.stack i hi).2⟩


theorem rowAddr (s : State) (q : Request) : peerAddr (ptr s) q = ptr s+word (row q) := by
  unfold peerAddr row Peer.stride word
  rw [peerWord,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm (word q.peers.start)]
  rfl

theorem headerValue (e : CallBoundary b s q) (h : index q < q.peers.count) :
    Memory.read64 (staged s) (peerAddr (ptr s) q) = q.header (row q) := by
  have within : row q + 8 ≤ q.key.extent := by
    have room := e.valid.peers.inState
    unfold row Peer.stride
    unfold Peer.stride at room
    omega
  refine Eq.trans ?_ (e.fields.header h)
  rw [rowAddr]
  exact readFixed e _ within (stagedAll s)

theorem messageValue (e : CallBoundary b s q) (h : Stable (scratch s) s.mem m) :
    Memory.read64 m (arg s+280) = msg q := by
  refine Eq.trans ?_ e.fields.message
  apply h.read64
  intro j hj g
  exact (e.separate _ (.inl g)).2.1 (subrange 280 (by decide) ⟨⟨j,hj⟩,rfl⟩)

theorem metadataValue (e : CallBoundary b s q) (h : Stable (scratch s) s.mem m) :
    Memory.read64 m (arg s+288) = metaLen q := by
  refine Eq.trans ?_ e.fields.metadata
  apply h.read64
  intro j hj g
  exact (e.separate _ (.inl g)).2.1 (subrange 288 (by decide) ⟨⟨j,hj⟩,rfl⟩)


theorem indexedSafe (s : State) (q : Request) :
    Stable (Contains (frame s+40) 40) (staged s) (indexed s q) :=
  (Stable.refl _ _).word (fun _ h => innerWord s 0 (by decide) h)
theorem cacheSafe (s : State) (q : Request) :
    Stable (Contains (frame s+40) 40) (staged s) (cached s q) :=
  (indexedSafe s q).word (fun _ h => innerWord s 16 (by decide) h)
theorem searchSafe (s : State) (q : Request) :
    Stable (Contains (frame s+40) 40) (staged s) (searching s q) := cacheSafe s q
theorem locationSafe (s : State) (q : Request) :
    Stable (Contains (frame s+40) 40) (staged s) (located s q) :=
  (searchSafe s q).word (fun _ h => innerWord s 8 (by decide) h)

theorem restStack (h : Stable (Contains (frame s+40) 40) (staged s) m) (q : Request) :
    Stable (Rest s q) (staged s) m := widen h (fun _ h => .inl h)
theorem scratchWrites (h : Stable (Contains (frame s+40) 40) (staged s) m) :
    Stable (scratch s) s.mem m :=
  thenWrite (stagedAll s) (widen h (fun _ h => subrange 40 (by decide) h))


theorem readySafe (s : State) (q : Request) :
    Stable (Contains (frame s+40) 40) (staged s) (ready s q) := by
  unfold ready
  split
  · exact cacheSafe s q
  · exact locationSafe s q

end Libp2p.OnPartialSend.ARM64
