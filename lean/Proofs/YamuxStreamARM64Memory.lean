import Proofs.StreamNewARM64Equal
import Proofs.MuxFindARM64Equal
import Proofs.MuxRstARM64Equal
import Proofs.YamuxStreamReference
import Proofs.YamuxStreamARM64Segments
import Models.YamuxStreamARM64Contract
namespace Libp2p.YamuxStream.ARM64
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


theorem savedPair (s : State) : Stable (localBytes s) s.mem (inputs s) :=
  ((paired s).word (fun _ h => frameWord s 16 (by decide) h)).word
    (fun _ h => frameWord s 24 (by decide) h)

theorem savedAll (s : State) : Stable (localBytes s) s.mem (saved s) :=
  (savedPair s).word (fun _ h => frameWord s 32 (by decide) h)

theorem localImage (e : CallBoundary b s q) (h : Stable (localBytes s) s.mem m) : HasImage b m :=
  loaded e (widen h (fun _ h => .inl (.inl h)))

def Rest (s : State) (q : Request) (a : Word) :=
  Contains (frame s-80) 80 a ∨ Contains (frame s+40) 40 a ∨ Contains (ptr s) q.stream.extent a ∨ Contains (out s) 8 a

theorem innerWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 40)
    (ha : Contains (frame s+word (40 + i)) 8 a) : Contains (frame s+40) 40 a := by
  unfold word at ha
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at ha
  exact subrange i h ha

theorem restOwned {a : Word} (h : Rest s q a) : owned s q a := by
  rcases h with h|h|h
  · exact .inl (.inr h)
  · exact .inl (.inl (subrange 40 (by decide) h))
  · exact .inr h

theorem allChanges (h : Stable (Rest s q) (saved s) m) : Stable (owned s q) s.mem m :=
  thenWrite (widen (savedAll s) (fun _ d => .inl (.inl d))) (widen h (fun _ d => restOwned d))

theorem stackKeep (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 40) :
    m.read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
  apply h.read64
  intro j hj a
  have atFrame : localBytes s (frame s+word i+word j) :=
    frameWord s i (by omega) ⟨⟨j,hj⟩,rfl⟩
  have separate := e.stackApart _ (.inl atFrame)
  rcases a with ⟨⟨k,hk⟩,eq⟩|⟨⟨k,hk⟩,eq⟩|h|h
  · change frame s+word i+word j = frame s-80+word k at eq
    unfold word at eq; bv_omega
  · change frame s+word i+word j = frame s+40+word k at eq
    unfold word at eq; bv_omega
  · exact separate.1 h
  · exact separate.2 h

theorem readLater {a : Word} (i j : Nat) (hi : i+8 ≤ j) (hj : j ≤ 72) (v : Word) :
    (m.write64 (a+word j) v).read64 (a+word i) = m.read64 (a+word i) := by
  have change : Stable (Contains (a+word j) 8) m (m.write64 (a+word j) v) :=
    (Stable.refl _ _).word (fun _ w => w)
  apply change.read64
  rintro k hk ⟨⟨l,hl⟩,eq⟩
  change a+word i+word k = a+word j+word l at eq
  unfold word at eq; bv_omega

theorem keep0 (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m) :
    m.read64 (frame s) = s.readReg64 .x29 := by
  have eq := stackKeep e h 0 (by decide)
  have eq := eq.trans (readLater (a:=frame s) (m:=(inputs s)) 0 32 (by decide) (by decide) (out s))
  have eq := eq.trans (readLater (a:=frame s) (m:=((pair s).write64 (frame s+16) (ptr s))) 0 24 (by decide) (by decide) (arg s))
  have eq := eq.trans (readLater (a:=frame s) (m:=(pair s)) 0 16 (by decide) (by decide) (ptr s))
  have eq := eq.trans (readLater (a:=frame s) (m:=(s.mem.write64 (frame s) (s.readReg64 .x29))) 0 8 (by decide) (by decide) (s.readReg64 .lr))
  have last := readWordWrite s.mem (frame s) (s.readReg64 .x29)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at eq
  exact eq.trans last

theorem keep8 (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m) :
    m.read64 (frame s+8) = s.readReg64 .lr := by
  have eq := stackKeep e h 8 (by decide)
  have eq := eq.trans (readLater (a:=frame s) (m:=(inputs s)) 8 32 (by decide) (by decide) (out s))
  have eq := eq.trans (readLater (a:=frame s) (m:=((pair s).write64 (frame s+16) (ptr s))) 8 24 (by decide) (by decide) (arg s))
  have eq := eq.trans (readLater (a:=frame s) (m:=(pair s)) 8 16 (by decide) (by decide) (ptr s))
  have last := readWordWrite (s.mem.write64 (frame s) (s.readReg64 .x29)) (frame s+8) (s.readReg64 .lr)
  exact eq.trans last

theorem keep16 (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m) :
    m.read64 (frame s+16) = ptr s := by
  have eq := stackKeep e h 16 (by decide)
  have eq := eq.trans (readLater (a:=frame s) (m:=(inputs s)) 16 32 (by decide) (by decide) (out s))
  have eq := eq.trans (readLater (a:=frame s) (m:=((pair s).write64 (frame s+16) (ptr s))) 16 24 (by decide) (by decide) (arg s))
  have last := readWordWrite (pair s) (frame s+16) (ptr s)
  exact eq.trans last

theorem keep24 (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m) :
    m.read64 (frame s+24) = arg s := by
  have eq := stackKeep e h 24 (by decide)
  have eq := eq.trans (readLater (a:=frame s) (m:=(inputs s)) 24 32 (by decide) (by decide) (out s))
  have last := readWordWrite ((pair s).write64 (frame s+16) (ptr s)) (frame s+24) (arg s)
  exact eq.trans last

theorem keep32 (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m) :
    m.read64 (frame s+32) = out s := by
  have eq := stackKeep e h 32 (by decide)
  have last := readWordWrite (inputs s) (frame s+32) (out s)
  exact eq.trans last


structure Live (s t : State) (atPC : Word) : Prop where
  pc : t.pc = atPC
  running : t.status = .Running
  sp : t.sp = frame s
  fp : t.readReg64 .x29 = frame s
  env : ambient t = ambient {s with sp := frame s}
  regs : Kept s t


theorem ownerRange (v : Valid q) :
    2008 ≤ (conn q).toNat ∧ (conn q).toNat+1680 ≤ q.stream.streams.offset :=
  StreamNew.ownerRange v.stream

theorem fixed (v : Valid q) {i : Nat} (hi : i ≤ q.stream.streams.offset) : i ≤ q.stream.extent :=
  Nat.le_trans hi (Nat.le_trans (Nat.le_add_right _ _) v.stream.storage)

theorem readFixed (e : CallBoundary b s q) (i : Nat) (hi : i+8 ≤ q.stream.streams.offset)
    (h : Stable (localBytes s) s.mem m) :
    m.read64 (ptr s+word i) = s.mem.read64 (ptr s+word i) := by
  apply h.read64
  intro j hj inner
  exact (e.stackApart _ (.inl inner)).1 (subrange i (fixed e.valid hi) ⟨⟨j,hj⟩,rfl⟩)

theorem pre1 (s : State) (q : Request) :
    Stable (localBytes s) s.mem (connected s q) :=
  (savedAll s).word (fun _ h => frameWord s 64 (by decide) h)
theorem pre2 (s : State) (q : Request) :
    Stable (localBytes s) s.mem (queried s q) :=
  (pre1 s q).word (fun _ h => frameWord s 40 (by decide) h)
theorem pre3 (s : State) (q : Request) :
    Stable (localBytes s) s.mem (ticket s q) :=
  (pre2 s q).word (fun _ h => frameWord s 48 (by decide) h)
theorem pre4 (s : State) (q : Request) :
    Stable (localBytes s) s.mem (prepared s q) :=
  (pre3 s q).word (fun _ h => frameWord s 56 (by decide) h)

theorem initialRest (s : State) (q : Request) :
    Stable (Rest s q) (saved s) (initial s q) :=
  ((((Stable.refl (Rest s q) (saved s)).word
    (fun _ h => .inr (.inl (innerWord s 24 (by decide) h)))).word
    (fun _ h => .inr (.inl (innerWord s 0 (by decide) h)))).word
    (fun _ h => .inr (.inl (innerWord s 8 (by decide) h)))).word
    (fun _ h => .inr (.inl (innerWord s 16 (by decide) h)))

theorem foundRest (s : State) (q : Request) :
    Stable (Rest s q) (saved s) (found s q) :=
  (initialRest s q).word (fun _ h => .inr (.inr (.inr h)))

end Libp2p.YamuxStream.ARM64
