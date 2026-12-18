import Proofs.QuicEmitARM64Storage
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


theorem stackOther (s : State) (m : Memory) (v : Word) (i j : Nat)
    (lo : i+8 ≤ j ∨ j+8 ≤ i) (hi : i+8 ≤ 128) (hj : j+8 ≤ 128) :
    Memory.read64 (Memory.write64 m (frame s+word j) v) (frame s+word i) = Memory.read64 m (frame s+word i) := by
  have h : Stable (Contains (frame s+word j) 8) m (Memory.write64 m (frame s+word j) v) :=
    (Stable.refl _ _).word (fun _ g => g)
  apply readAside (sameCells h)
  rintro x ⟨k,rfl⟩ ⟨l,eq⟩
  simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
  omega

theorem stackKeep (e : Boundary b s q initial) (stable : Stable (rest s q) m n)
    (i : Nat) (lo : 0 ≤ i) (hi : i+8 ≤ 96) :
    Memory.read64 n (frame s+word i) = Memory.read64 m (frame s+word i) := by
  apply readAside (sameCells stable)
  intro x hx
  have localx := stackStore s i (by omega) _ hx
  rintro (h|h|h)
  · obtain ⟨k,rfl⟩ := hx
    obtain ⟨l,eq⟩ := h
    simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (96 : Word).toNat = 96 by decide] at this
    omega
  · obtain ⟨k,rfl⟩ := hx
    obtain ⟨l,eq⟩ := h
    simp only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (-( 64 : Word)).toNat = 2^64-64 by decide] at this
    omega
  · exact e.stackApart _ localx h

def spills (s : State) :=
  let m := s.mem
  let m := Memory.write64 m (frame s) (s.readReg64 (.gpr 29))
  let m := Memory.write64 m (frame s+8#64) (s.readReg64 (.gpr 30))
  let m := Memory.write64 m (frame s+16#64) (s.readReg64 (.gpr 19))
  let m := Memory.write64 m (frame s+24#64) (s.readReg64 (.gpr 20))
  let m := Memory.write64 m (frame s+32#64) (s.readReg64 (.gpr 21))
  let m := Memory.write64 m (frame s+40#64) (s.readReg64 (.gpr 22))
  let m := Memory.write64 m (frame s+48#64) (s.readReg64 (.gpr 23))
  let m := Memory.write64 m (frame s+56#64) (s.readReg64 (.gpr 24))
  let m := Memory.write64 m (frame s+64#64) (s.readReg64 (.gpr 25))
  let m := Memory.write64 m (frame s+72#64) (s.readReg64 (.gpr 26))
  let m := Memory.write64 m (frame s+80#64) (s.readReg64 (.gpr 27))
  let m := Memory.write64 m (frame s+88#64) (s.readReg64 (.gpr 28))
  m

theorem spilled (s : State) : Stable (scratch s) s.mem (spills s) := by
  unfold spills
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 88 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 80 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 72 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 64 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 56 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 48 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 40 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 32 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 24 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 16 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 8 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 0 (by decide)
  exact Stable.refl _ _


theorem allChanges (h : Stable (rest s q) (spills s) n) : Stable (owned s q) s.mem n :=
  thenWrite (widen (spilled s) (fun _ g => .inl g)) (widen h (restOwned s q))

theorem restored (e : Boundary b s q initial) (h : Stable (rest s q) (spills s) n) :
    Memory.read64 n (frame s) = (s.readReg64 (.gpr 29)) ∧
    Memory.read64 n (frame s+8#64) = (s.readReg64 (.gpr 30)) ∧
    Memory.read64 n (frame s+16#64) = (s.readReg64 (.gpr 19)) ∧
    Memory.read64 n (frame s+24#64) = (s.readReg64 (.gpr 20)) ∧
    Memory.read64 n (frame s+32#64) = (s.readReg64 (.gpr 21)) ∧
    Memory.read64 n (frame s+40#64) = (s.readReg64 (.gpr 22)) ∧
    Memory.read64 n (frame s+48#64) = (s.readReg64 (.gpr 23)) ∧
    Memory.read64 n (frame s+56#64) = (s.readReg64 (.gpr 24)) ∧
    Memory.read64 n (frame s+64#64) = (s.readReg64 (.gpr 25)) ∧
    Memory.read64 n (frame s+72#64) = (s.readReg64 (.gpr 26)) ∧
    Memory.read64 n (frame s+80#64) = (s.readReg64 (.gpr 27)) ∧
    Memory.read64 n (frame s+88#64) = (s.readReg64 (.gpr 28)) := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have keep := stackKeep e h 0 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 0+8 ≤ j ∨ j+8 ≤ 0) (hi : j+8 ≤ 128) := stackOther s m v 0 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    rw [skip _ _ 72 (by decide) (by decide)]
    rw [skip _ _ 64 (by decide) (by decide)]
    rw [skip _ _ 56 (by decide) (by decide)]
    rw [skip _ _ 48 (by decide) (by decide)]
    rw [skip _ _ 40 (by decide) (by decide)]
    rw [skip _ _ 32 (by decide) (by decide)]
    rw [skip _ _ 24 (by decide) (by decide)]
    rw [skip _ _ 16 (by decide) (by decide)]
    rw [skip _ _ 8 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 8 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 8+8 ≤ j ∨ j+8 ≤ 8) (hi : j+8 ≤ 128) := stackOther s m v 8 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    rw [skip _ _ 72 (by decide) (by decide)]
    rw [skip _ _ 64 (by decide) (by decide)]
    rw [skip _ _ 56 (by decide) (by decide)]
    rw [skip _ _ 48 (by decide) (by decide)]
    rw [skip _ _ 40 (by decide) (by decide)]
    rw [skip _ _ 32 (by decide) (by decide)]
    rw [skip _ _ 24 (by decide) (by decide)]
    rw [skip _ _ 16 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 16 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 16+8 ≤ j ∨ j+8 ≤ 16) (hi : j+8 ≤ 128) := stackOther s m v 16 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    rw [skip _ _ 72 (by decide) (by decide)]
    rw [skip _ _ 64 (by decide) (by decide)]
    rw [skip _ _ 56 (by decide) (by decide)]
    rw [skip _ _ 48 (by decide) (by decide)]
    rw [skip _ _ 40 (by decide) (by decide)]
    rw [skip _ _ 32 (by decide) (by decide)]
    rw [skip _ _ 24 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 24 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 24+8 ≤ j ∨ j+8 ≤ 24) (hi : j+8 ≤ 128) := stackOther s m v 24 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    rw [skip _ _ 72 (by decide) (by decide)]
    rw [skip _ _ 64 (by decide) (by decide)]
    rw [skip _ _ 56 (by decide) (by decide)]
    rw [skip _ _ 48 (by decide) (by decide)]
    rw [skip _ _ 40 (by decide) (by decide)]
    rw [skip _ _ 32 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 32 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 32+8 ≤ j ∨ j+8 ≤ 32) (hi : j+8 ≤ 128) := stackOther s m v 32 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    rw [skip _ _ 72 (by decide) (by decide)]
    rw [skip _ _ 64 (by decide) (by decide)]
    rw [skip _ _ 56 (by decide) (by decide)]
    rw [skip _ _ 48 (by decide) (by decide)]
    rw [skip _ _ 40 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 40 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 40+8 ≤ j ∨ j+8 ≤ 40) (hi : j+8 ≤ 128) := stackOther s m v 40 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    rw [skip _ _ 72 (by decide) (by decide)]
    rw [skip _ _ 64 (by decide) (by decide)]
    rw [skip _ _ 56 (by decide) (by decide)]
    rw [skip _ _ 48 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 48 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 48+8 ≤ j ∨ j+8 ≤ 48) (hi : j+8 ≤ 128) := stackOther s m v 48 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    rw [skip _ _ 72 (by decide) (by decide)]
    rw [skip _ _ 64 (by decide) (by decide)]
    rw [skip _ _ 56 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 56 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 56+8 ≤ j ∨ j+8 ≤ 56) (hi : j+8 ≤ 128) := stackOther s m v 56 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    rw [skip _ _ 72 (by decide) (by decide)]
    rw [skip _ _ 64 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 64 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 64+8 ≤ j ∨ j+8 ≤ 64) (hi : j+8 ≤ 128) := stackOther s m v 64 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    rw [skip _ _ 72 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 72 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 72+8 ≤ j ∨ j+8 ≤ 72) (hi : j+8 ≤ 128) := stackOther s m v 72 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    rw [skip _ _ 80 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 80 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Memory) (v : Word) (j : Nat) (sep : 80+8 ≤ j ∨ j+8 ≤ 80) (hi : j+8 ≤ 128) := stackOther s m v 80 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 88 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 88 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    exact stored _ _ _

end Libp2p.QuicEmit.ARM64
