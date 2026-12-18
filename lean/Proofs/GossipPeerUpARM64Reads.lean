import Proofs.GossipPeerUpARM64Common
namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem readDisjoint {a : Word} (i j : Nat) (hi : i+8 ≤ j ∨ j+8 ≤ i) (hj : i+8 ≤ 2^64) (hk : j+8 ≤ 2^64) (v : Word) :
    (m.write64 (a+word j) v).read64 (a+word i) = m.read64 (a+word i) := by
  have change : Stable (Contains (a+word j) 8) m (m.write64 (a+word j) v) :=
    (Stable.refl _ _).word (fun _ w => w)
  apply change.read64
  rintro k hk ⟨⟨l,hl⟩,eq⟩
  change a+word i+word k = a+word j+word l at eq
  unfold word at eq; bv_omega


theorem lookupTable (e : CallBoundary b s q) :
    Memory.read64 (lookupMem s q) (ptr s+1480) = word q.rings := by
  have cap := e.valid.stream.table.cap
  change q.extent ≤ 2^64 at cap
  obtain ⟨_,lo,hi⟩ := e.valid.size
  have lt := e.valid.peer
  let off := q.peers + q.index * 184
  have fit : off + 184 ≤ q.extent ∧ 2008 ≤ off := by unfold off; omega
  have loc (i : Nat) : ptr s+peer q+word i = ptr s+word (off + i) := by
    simp [word,peer,off,BitVec.ofNat_add,BitVec.add_assoc]
  unfold lookupMem reset
  rw [show ptr s+peer q+176 = ptr s+word (off+176) from loc 176,
      show ptr s+peer q+168 = ptr s+word (off+168) from loc 168]
  exact (readDisjoint (a:=ptr s) 1480 (off+176) (by omega) (by decide) (by omega) 0).trans
    ((readDisjoint (a:=ptr s) 1480 (off+168) (by omega) (by decide) (by omega) 0).trans
      ((readFixed e 1480 (by omega) (savedAll s q)).trans e.fields.ringBase))

theorem lookupKey (e : CallBoundary b s q) :
    Memory.read64 (lookupMem s q) (arg s) = word q.index := by
  have g := headerRead e (resetSafe e) 0 (by decide)
  simp [word] at g
  exact g.trans e.fields.index

theorem slot0 (b : Word) (s : State) (q : Request) :
    Memory.read64 (wipeMem b s q) (frame s+48) = ring q := by
  unfold wipeMem descriptor
  refine (readDisjoint (a:=frame s) 48 72 (by decide) (by decide) (by decide) _).trans ?_
  refine (readDisjoint (a:=frame s) 48 64 (by decide) (by decide) (by decide) _).trans ?_
  refine (readDisjoint (a:=frame s) 48 56 (by decide) (by decide) (by decide) _).trans ?_
  exact readWordWrite _ _ _

theorem slot8 (b : Word) (s : State) (q : Request) :
    Memory.read64 (wipeMem b s q) (frame s+56) = word (bytes q) := by
  unfold wipeMem descriptor
  refine (readDisjoint (a:=frame s) 56 72 (by decide) (by decide) (by decide) _).trans ?_
  refine (readDisjoint (a:=frame s) 56 64 (by decide) (by decide) (by decide) _).trans ?_
  exact readWordWrite _ _ _

theorem slot16 (b : Word) (s : State) (q : Request) :
    Memory.read64 (wipeMem b s q) (frame s+64) = 0 := by
  unfold wipeMem descriptor
  refine (readDisjoint (a:=frame s) 64 72 (by decide) (by decide) (by decide) _).trans ?_
  exact readWordWrite _ _ _

theorem slot24 (b : Word) (s : State) (q : Request) :
    Memory.read64 (wipeMem b s q) (frame s+72) = word (bytes q) := by
  unfold wipeMem descriptor
  exact readWordWrite _ _ _

end Libp2p.GossipPeerUp.ARM64
