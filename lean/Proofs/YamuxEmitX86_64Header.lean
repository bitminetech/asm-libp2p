import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.YamuxEmitX86_64Bytes
namespace Libp2p.YamuxEmit.X86_64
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

def targetBytes (s : Cpu) (q : Request) := Region (dst s) (span q)
def publish (s : Cpu) (q : Request) (g : Cursor) (h : Header) (m : Mem) :=
  YamuxHeader.X86_64.writeBytes m ((buffers s).pos q g) (Header.bytes q h)

private theorem splitBytes (q : Request) (h : Header) :
    Header.bytes q h = [(Header.bytes q h)[0]!,(Header.bytes q h)[1]!,(Header.bytes q h)[2]!,(Header.bytes q h)[3]!,(Header.bytes q h)[4]!,(Header.bytes q h)[5]!,(Header.bytes q h)[6]!,(Header.bytes q h)[7]!,(Header.bytes q h)[8]!,(Header.bytes q h)[9]!,(Header.bytes q h)[10]!,(Header.bytes q h)[11]!] := by rfl

private theorem byteStable (u : Stable P m n) {x : Word} (hx : P x) (v : BitVec 8) :
    Stable P m (n.write x v) := by
  intro y hy
  have ne : y ≠ x := fun eq => hy (eq.symm ▸ hx)
  rw [Mem.read_write_ne _ _ _ _ ne,u _ hy]

theorem fitsOutput {g : Cursor} (s : Cpu) (enough : (g.pos q).toNat+12 ≤ span q)
    (k : Nat) (hk : k < 12) : targetBytes s q ((buffers s).pos q g+word k) := by
  apply sub (g.pos q).toNat enough
  simp only [word,BitVec.ofNat_toNat]
  exact ⟨k,hk,rfl⟩

theorem publishStable {g : Cursor} (s : Cpu) (enough : (g.pos q).toNat+12 ≤ span q)
    (h : Header) (st : Stable P m n) (inc : ∀ a, targetBytes s q a → P a) :
    Stable P m (publish s q g h n) := by
  unfold publish
  rw [splitBytes]
  simp [YamuxHeader.X86_64.writeBytes,BitVec.add_assoc]
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 11 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 10 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 9 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 8 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 7 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 6 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 5 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 4 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 3 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 2 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 1 (by decide))) _
  refine byteStable ?_ (inc _ (by simpa [word] using fitsOutput s enough 0 (by decide))) _
  exact st

theorem publishAgree {g : Cursor} (s : Cpu) (q : Request) (h : Header) (ag : Agree P m n) :
    Agree P (publish s q g h m) (publish s q g h n) := by
  unfold publish
  rw [splitBytes]
  simp only [YamuxHeader.X86_64.writeBytes]
  repeat' apply Agree.byte
  exact ag

theorem publishRest {g : Cursor} (enough : (g.pos q).toNat+12 ≤ span q) (h : Header)
    (st : Stable (rest s q) (spills s) n) : Stable (rest s q) (spills s) (publish s q g h n) :=
  publishStable s enough h st (fun _ x => .inr (.inr (.inr (.inr x))))

theorem firstWrite {g : Cursor} (s : Cpu) (enough : (g.pos q).toNat+12 ≤ span q)
    (m : Mem) (v : Word) :
    Stable (targetBytes s q) m (write m ((buffers s).pos q g) v) := by
  apply (self _ _).word
  intro x hx
  apply sub (g.pos q).toNat (by omega : (g.pos q).toNat+8 ≤ span q)
  simpa [word,Addresses.pos,buffers] using hx

theorem priorState {g : Cursor} (e : Boundary r b s q initial) (enough : (g.pos q).toNat+12 ≤ span q)
    (h : Header) (m : Mem) (i : Nat) (fit : Fits q i) :
    read (publish s q g h m) (ptr s+word i) = read m (ptr s+word i) :=
  readAside (sameCells (publishStable s enough h (self _ _) (fun _ x => x)))
    (fun _ x => e.outputApart _ (sub i fit.2 x))

theorem priorStack {g : Cursor} (e : Boundary r b s q initial) (enough : (g.pos q).toNat+12 ≤ span q)
    (h : Header) (m : Mem) (i : Nat) (hi : i+8 ≤ 152) :
    read (publish s q g h m) (frame s+word i) = read m (frame s+word i) :=
  readAside (sameCells (publishStable s enough h (self _ _) (fun _ x => x)))
    (fun _ x y => e.stackApart _ (stackStore s i hi _ x) (.inr (.inr y)))

theorem publishEq {g : Cursor} (e : Boundary r b s q initial) (enough : (g.pos q).toNat+12 ≤ span q)
    (h : Header) (m : Mem) (bytes : ∀ k < 12, m.read ((buffers s).args+32+word k) = (Header.bytes q h)[k]!) :
    let a := (buffers s).args+32
    let d := (buffers s).pos q g
    let u := write m d (read m a)
    u.writeSize .d (d+8) (Value.trunc .d (Value.trunc .d (u.readSize .d (a+8)))) = publish s q g h m := by
  let a := (buffers s).args+32
  let d := (buffers s).pos q g
  let u := write m d (read m a)
  have stable := sameCells (firstWrite s enough m (read m a))
  have after (k : Nat) (hk : k < 4) :
      u.read (a+8+word k) = (Header.bytes q h)[8+k]! := by
    have scratchByte : scratch s (a+8+word k) := by
      have : Region (frame s+word 72) 8 (frame s+word 72+word k) :=
        ⟨k,by omega,rfl⟩
      simpa [a,buffers,word,BitVec.add_assoc] using stackStore s 72 (by decide) _ this
    have atByte := stable _ (fun x => e.stackApart _ scratchByte (.inr (.inr x)))
    have r : u.read (a+8+word k) = m.read (a+8+word k) := by
      exact atByte
    rw [r]
    simpa only [a,word,BitVec.ofNat_add,BitVec.add_assoc] using bytes (8+k) (by omega)
  change u.writeSize .d (d+8) (Value.trunc .d (Value.trunc .d (u.readSize .d (a+8)))) = _
  rw [copied4]
  have before (k : Nat) (hk : k < 8) : m.read (a+word k) = (Header.bytes q h)[k]! := bytes k (by omega)
  rw [after 0 (by decide)]
  rw [after 1 (by decide)]
  rw [after 2 (by decide)]
  rw [after 3 (by decide)]
  unfold u
  unfold write read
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
  simp [d,YamuxHeader.X86_64.writeBytes,BitVec.add_assoc]

end Libp2p.YamuxEmit.X86_64
