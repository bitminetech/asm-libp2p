import Proofs.YamuxEmitARM64Bytes
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

def targetBytes (s : State) (q : Request) := Contains (dst s) (span q)
def publish (s : State) (q : Request) (g : Cursor) (h : Header) (m : Memory) :=
  Memory.writeBytes m ((buffers s).pos q g) (Header.bytes q h)

private theorem splitBytes (q : Request) (h : Header) :
    Header.bytes q h = [(Header.bytes q h)[0]!,(Header.bytes q h)[1]!,(Header.bytes q h)[2]!,(Header.bytes q h)[3]!,(Header.bytes q h)[4]!,(Header.bytes q h)[5]!,(Header.bytes q h)[6]!,(Header.bytes q h)[7]!,(Header.bytes q h)[8]!,(Header.bytes q h)[9]!,(Header.bytes q h)[10]!,(Header.bytes q h)[11]!] := by rfl

theorem fitsOutput {g : Cursor} (s : State) (enough : (g.pos q).toNat+12 ≤ span q)
    (k : Nat) (hk : k < 12) : targetBytes s q ((buffers s).pos q g+word k) := by
  apply SeenFind.subrange (g.pos q).toNat enough
  simp only [word,BitVec.ofNat_toNat]
  exact ⟨⟨k,hk⟩,rfl⟩

theorem publishStable {g : Cursor} (s : State) (enough : (g.pos q).toNat+12 ≤ span q)
    (h : Header) (st : Stable P m n) (inc : ∀ a, targetBytes s q a → P a) :
    Stable P m (publish s q g h n) := by
  unfold publish
  rw [splitBytes]
  simp [Memory.writeBytes,BitVec.add_assoc]
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 11 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 10 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 9 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 8 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 7 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 6 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 5 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 4 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 3 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 2 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 1 (by decide))) _
  refine ChunkTake.ARM64.byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 0 (by decide))) _
  exact st

theorem publishAgree {g : Cursor} (s : State) (q : Request) (h : Header) (ag : Agree P m n) :
    Agree P (publish s q g h m) (publish s q g h n) := by
  unfold publish
  rw [splitBytes]
  simp only [Memory.writeBytes]
  repeat' apply Agree.byte
  exact ag

theorem publishRest {g : Cursor} (enough : (g.pos q).toNat+12 ≤ span q) (h : Header)
    (st : Stable (rest s q) (spills s) n) : Stable (rest s q) (spills s) (publish s q g h n) :=
  publishStable s enough h st (fun _ x => .inr (.inr (.inr (.inr x))))

theorem firstWrite {g : Cursor} (s : State) (enough : (g.pos q).toNat+12 ≤ span q)
    (m : Memory) (v : Word) :
    Stable (targetBytes s q) m (Memory.write64 m ((buffers s).pos q g) v) := by
  apply (Stable.refl _ _).word
  intro x hx
  apply SeenFind.subrange (g.pos q).toNat (by omega : (g.pos q).toNat+8 ≤ span q)
  simpa [word,Addresses.pos,buffers] using hx

theorem priorState {g : Cursor} (e : Boundary b s q initial) (enough : (g.pos q).toNat+12 ≤ span q)
    (h : Header) (m : Memory) (i : Nat) (fit : Fits q i) :
    Memory.read64 (publish s q g h m) (ptr s+word i) = Memory.read64 m (ptr s+word i) :=
  readAside (sameCells (publishStable s enough h (Stable.refl _ _) (fun _ x => x)))
    (fun _ x => e.outputApart _ (SeenFind.subrange i fit.2 x))

theorem priorStack {g : Cursor} (e : Boundary b s q initial) (enough : (g.pos q).toNat+12 ≤ span q)
    (h : Header) (m : Memory) (i : Nat) (hi : i+8 ≤ 160) :
    Memory.read64 (publish s q g h m) (frame s+word i) = Memory.read64 m (frame s+word i) :=
  readAside (sameCells (publishStable s enough h (Stable.refl _ _) (fun _ x => x)))
    (fun _ x y => e.stackApart _ (stackStore s i hi _ x) (.inr (.inr y)))

theorem publishEq {g : Cursor} (e : Boundary b s q initial) (enough : (g.pos q).toNat+12 ≤ span q)
    (h : Header) (m : Memory) (bytes : ∀ k < 12, m.read8 ((buffers s).args+32+word k) = (Header.bytes q h)[k]!) :
    let a := (buffers s).args+32
    let d := (buffers s).pos q g
    let u := Memory.write64 m d (Memory.read64 m a)
    u.write32 (d+8) (u.read32 (a+8)) = publish s q g h m := by
  let a := (buffers s).args+32
  let d := (buffers s).pos q g
  let u := Memory.write64 m d (Memory.read64 m a)
  have stable := sameCells (firstWrite s enough m (Memory.read64 m a))
  have after (k : Nat) (hk : k < 4) :
      u.read8 (a+8+word k) = (Header.bytes q h)[8+k]! := by
    have scratchByte : scratch s (a+8+word k) := by
      have : Contains (frame s+word 136) 8 (frame s+word 136+word k) :=
        ⟨⟨k,by omega⟩,rfl⟩
      simpa [a,buffers,word,BitVec.add_assoc] using stackStore s 136 (by decide) _ this
    have atByte := stable _ (fun x => e.stackApart _ scratchByte (.inr (.inr x)))
    have r : u.read8 (a+8+word k) = m.read8 (a+8+word k) := by
      change Memory.read8 (Memory.write64 m _ _) _ = _
      unfold Memory.read8
      unfold d at *
      rw [atByte]
    rw [r]
    simpa only [a,word,BitVec.ofNat_add,BitVec.add_assoc] using bytes (8+k) (by omega)
  change u.write32 (d+8) (u.read32 (a+8)) = _
  rw [copied4]
  have before (k : Nat) (hk : k < 8) : m.read8 (a+word k) = (Header.bytes q h)[k]! := bytes k (by omega)
  rw [after 0 (by decide)]
  rw [after 1 (by decide)]
  rw [after 2 (by decide)]
  rw [after 3 (by decide)]
  unfold u
  rw [copied8]
  rw [before 0 (by decide)]
  rw [before 1 (by decide)]
  rw [before 2 (by decide)]
  rw [before 3 (by decide)]
  rw [before 4 (by decide)]
  rw [before 5 (by decide)]
  rw [before 6 (by decide)]
  rw [before 7 (by decide)]
  unfold publish
  conv => rhs; rw [splitBytes]
  simp [d,Memory.writeBytes,BitVec.add_assoc]

end Libp2p.YamuxEmit.ARM64
