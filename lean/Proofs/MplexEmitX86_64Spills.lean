import Proofs.MplexEmitX86_64Storage
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem stackOther (s : Cpu) (m : Mem) (v : Word) (i j : Nat)
    (lo : i+8 ≤ j ∨ j+8 ≤ i) (hi : i+8 ≤ 200) (hj : j+8 ≤ 200) :
    read (write m (frame s+word j) v) (frame s+word i) = read m (frame s+word i) := by
  have h : Stable (Region (frame s+word j) 8) m (write m (frame s+word j) v) :=
    (self _ _).word (fun _ g => g)
  apply readAside (sameCells h)
  rintro x ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
  omega

theorem stackKeep (e : Boundary r b s q initial) (stable : Stable (rest s q) m n)
    (i : Nat) (lo : 152 ≤ i) (hi : i+8 ≤ 200) :
    read n (frame s+word i) = read m (frame s+word i) := by
  apply readAside (sameCells stable)
  intro x hx
  have localx := stackStore s i (by omega) _ hx
  rintro (h|h|h)
  · obtain ⟨k,hk,rfl⟩ := hx
    obtain ⟨l,hl,eq⟩ := h
    simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (96 : Word).toNat = 96 by decide] at this
    omega
  · obtain ⟨k,hk,rfl⟩ := hx
    obtain ⟨l,hl,eq⟩ := h
    simp only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (-( 88 : Word)).toNat = 2^64-88 by decide] at this
    omega
  · exact e.stackApart _ localx h

def spills (s : Cpu) :=
  let m := s.mem
  let m := write m (frame s+192#64) s.regs.rbx
  let m := write m (frame s+184#64) s.regs.rbp
  let m := write m (frame s+176#64) s.regs.r12
  let m := write m (frame s+168#64) s.regs.r13
  let m := write m (frame s+160#64) s.regs.r14
  let m := write m (frame s+152#64) s.regs.r15
  m

theorem spilled (s : Cpu) : Stable (scratch s) s.mem (spills s) := by
  unfold spills
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 152 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 160 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 168 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 176 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 184 (by decide)
  apply Stable.word
  case fits => simpa only [word,BitVec.add_zero] using stackStore s 192 (by decide)
  exact self _ _

theorem allChanges (h : Stable (rest s q) (spills s) n) : Stable (owned s q) s.mem n :=
  chain (weaken (spilled s) (fun _ g => .inl g)) (weaken h (restOwned s q))

theorem restored (e : Boundary r b s q initial) (h : Stable (rest s q) (spills s) n) :
    read n (frame s+192#64) = s.regs.rbx ∧
    read n (frame s+184#64) = s.regs.rbp ∧
    read n (frame s+176#64) = s.regs.r12 ∧
    read n (frame s+168#64) = s.regs.r13 ∧
    read n (frame s+160#64) = s.regs.r14 ∧
    read n (frame s+152#64) = s.regs.r15 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have keep := stackKeep e h 192 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Mem) (v : Word) (j : Nat) (sep : 192+8 ≤ j ∨ j+8 ≤ 192) (hi : j+8 ≤ 200) := stackOther s m v 192 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 152 (by decide) (by decide)]
    rw [skip _ _ 160 (by decide) (by decide)]
    rw [skip _ _ 168 (by decide) (by decide)]
    rw [skip _ _ 176 (by decide) (by decide)]
    rw [skip _ _ 184 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 184 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Mem) (v : Word) (j : Nat) (sep : 184+8 ≤ j ∨ j+8 ≤ 184) (hi : j+8 ≤ 200) := stackOther s m v 184 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 152 (by decide) (by decide)]
    rw [skip _ _ 160 (by decide) (by decide)]
    rw [skip _ _ 168 (by decide) (by decide)]
    rw [skip _ _ 176 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 176 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Mem) (v : Word) (j : Nat) (sep : 176+8 ≤ j ∨ j+8 ≤ 176) (hi : j+8 ≤ 200) := stackOther s m v 176 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 152 (by decide) (by decide)]
    rw [skip _ _ 160 (by decide) (by decide)]
    rw [skip _ _ 168 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 168 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Mem) (v : Word) (j : Nat) (sep : 168+8 ≤ j ∨ j+8 ≤ 168) (hi : j+8 ≤ 200) := stackOther s m v 168 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 152 (by decide) (by decide)]
    rw [skip _ _ 160 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 160 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    have skip (m : Mem) (v : Word) (j : Nat) (sep : 160+8 ≤ j ∨ j+8 ≤ 160) (hi : j+8 ≤ 200) := stackOther s m v 160 j sep (by decide) hi
    try simp only [word,BitVec.add_zero] at skip
    rw [skip _ _ 152 (by decide) (by decide)]
    exact stored _ _ _
  · have keep := stackKeep e h 152 (by decide) (by decide)
    try simp only [word,BitVec.add_zero] at keep
    rw [keep]
    dsimp only [spills]
    exact stored _ _ _

end Libp2p.MplexEmit.X86_64
