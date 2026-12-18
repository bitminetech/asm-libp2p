import Proofs.QuicEmitARM64Flags
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}


theorem stateSkip (e : Boundary b s q initial) (m : Memory) (v : Word) (i j : Nat) (hi : Fits q i) (hj : j+8 ≤ 128) :
    Memory.read64 (Memory.write64 m (frame s+word j) v) (ptr s+word i) = Memory.read64 m (ptr s+word i) :=
  readState e (privateOf (stackStore s j hj) m v) i hi

theorem stackSkip (e : Boundary b s q initial) (m : Memory) (v : Word) (i j : Nat) (hi : i+8 ≤ 128) (hj : Fits q j) :
    Memory.read64 (Memory.write64 m (ptr s+word j) v) (frame s+word i) = Memory.read64 m (frame s+word i) := by
  have h : Stable (data s q) m (Memory.write64 m (ptr s+word j) v) :=
    (Stable.refl _ _).word (fun _ x => .inl (SeenFind.subrange j hj.2 x))
  exact readAside (sameCells h) (fun _ l => e.stackApart _ (stackStore s i hi _ l))

theorem stateOther (e : Boundary b s q initial) (m : Memory) (v : Word) (i j : Nat)
    (hi : Fits q i) (hj : Fits q j) (sep : i+8 ≤ j ∨ j+8 ≤ i) :
    Memory.read64 (Memory.write64 m (ptr s+word j) v) (ptr s+word i) = Memory.read64 m (ptr s+word i) := by
  have h : Stable (Contains (ptr s+word j) 8) m (Memory.write64 m (ptr s+word j) v) :=
    (Stable.refl _ _).word (fun _ x => x)
  apply readAside (sameCells h)
  rintro x ⟨k,rfl⟩ ⟨l,eq⟩
  simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
  have := e.stateSpan
  unfold Fits at *
  omega

theorem apartHead {c : Cursor} (v : Ready q c) (j : Nat) :
    q.slot+88+8 ≤ q.events+(c.pos+j) := by
  have inside := q.pick.inside
  have cap := v.table
  unfold Request.slot Slot.recordOffset
  rw [q.pick.stream]
  change _ + _ * 368 + 88 + 8 ≤ _
  omega

theorem starting (e : Boundary b s q initial) :
    Memory.read64 (spills s) (arg s) = q.conn ∧ Memory.read64 (spills s) (arg s+8) = word q.slot ∧
    Memory.read64 (spills s) ((buffers s).stream q+24) = initial.flags ∧
    Memory.read64 (spills s) ((buffers s).stream q+16) = q.wire := by
  have h := sameCells (spilled s)
  have start := e.view.original
  have safe (k : Nat) (hk : k+8 ≤ 16) :
      Memory.read64 (spills s) (arg s+word k) = Memory.read64 s.mem (arg s+word k) :=
    readAside h (fun a l g => e.inputApart _ (.inl g) (SeenFind.subrange k hk l))
  have zero := safe 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at zero
  refine ⟨zero.trans start.conn,(safe 8 (by decide)).trans start.slot,?_,?_⟩
  · have f := readState e h _ (streamField q 24 (by decide) (by decide))
    simp only [word,BitVec.ofNat_add,←BitVec.add_assoc] at f
    exact f.trans start.flags
  · have f := readState e h _ (streamField q 16 (by decide) (by decide))
    simp only [word,BitVec.ofNat_add,←BitVec.add_assoc] at f
    exact f.trans start.wire

theorem removeBase (a b : Word) : a + (b + -a) = b := by bv_omega

end Libp2p.QuicEmit.ARM64
