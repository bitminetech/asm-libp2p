import Proofs.HeapAllocX86_64Memory
import Proofs.GossipPeerUpX86_64Common
namespace Libp2p.GossipPeerUp.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem readDisjoint {a : Word} (i j : Nat) (hi : i+8 ≤ j ∨ j+8 ≤ i) (hj : i+8 ≤ 2^64) (hk : j+8 ≤ 2^64) (v : Word) :
    read (write m (a+word j) v) (a+word i) = read m (a+word i) := by
  have change : Stable (Region (a+word j) 8) m (write m (a+word j) v) :=
    (self _ _).word (fun _ w => w)
  apply change.read
  rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  unfold word at eq; bv_omega


theorem readLink (_e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ 136) (v : Word) :
    read (write m (link s) v) (frame s+word i) = read m (frame s+word i) := by
  have change : Stable (Region (link s) 8) m (write m (link s) v) :=
    wrote (self _ _) (fun _ h => h)
  apply change.read
  rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  unfold link word at eq; bv_omega

theorem stateLink (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ q.extent) (v : Word) :
    read (write m (link s) v) (ptr s+word i) = read m (ptr s+word i) := by
  have change : Stable (Region (link s) 8) m (write m (link s) v) :=
    wrote (self _ _) (fun _ h => h)
  exact change.read (fun _ h g => e.stackApart _ (.inr g) (sub i hi h))

theorem lookupTable (e : Boundary r b s q) :
    read (write (lookupMem s q) (link s) (b+80)) (ptr s+1480) = word q.rings := by
  have cap := e.valid.stream.table.cap
  change q.extent ≤ 2^64 at cap
  obtain ⟨_,lo,hi⟩ := e.valid.size
  have lt := e.valid.peer
  let off := q.peers + q.index * 184
  have fit : off + 184 ≤ q.extent ∧ 2008 ≤ off := by unfold off; omega
  have loc (i : Nat) : ptr s+peer q+word i = ptr s+word (off + i) := by
    simp [word,peer,off,BitVec.ofNat_add,BitVec.add_assoc]
  refine (stateLink e 1480 (by omega) _).trans ?_
  unfold lookupMem reset
  rw [show ptr s+peer q+176 = ptr s+word (off+176) from loc 176,
      show ptr s+peer q+168 = ptr s+word (off+168) from loc 168]
  exact (readDisjoint (a:=ptr s) 1480 (off+176) (by omega) (by decide) (by omega) 0).trans
    ((readDisjoint (a:=ptr s) 1480 (off+168) (by omega) (by decide) (by omega) 0).trans
      ((readFixed e 1480 (by omega) (savedAll s q)).trans e.fields.ringBase))

theorem lookupKey (e : Boundary r b s q) :
    read (write (lookupMem s q) (link s) (b+80)) (arg s) = word q.index := by
  have g := headerRead e (resetSafe e) 0 (by decide)
  simp [word] at g
  exact g.trans e.fields.index

theorem slot0 (b : Word) (s : Cpu) (q : Request) :
    read (wipeMem b s q) (frame s+64) = ring q := by
  unfold wipeMem descriptor
  refine (readDisjoint (a:=frame s) 64 88 (by decide) (by decide) (by decide) _).trans ?_
  refine (readDisjoint (a:=frame s) 64 80 (by decide) (by decide) (by decide) _).trans ?_
  refine (readDisjoint (a:=frame s) 64 72 (by decide) (by decide) (by decide) _).trans ?_
  exact stored _ _ _

theorem slot8 (e : Boundary r b s q) :
    read (write (wipeMem b s q) (link s) (b+143)) (frame s+72) = word (bytes q) := by
  refine (readLink e 72 (by decide) _).trans ?_
  unfold wipeMem descriptor
  refine (readDisjoint (a:=frame s) 72 88 (by decide) (by decide) (by decide) _).trans ?_
  refine (readDisjoint (a:=frame s) 72 80 (by decide) (by decide) (by decide) _).trans ?_
  exact stored _ _ _

theorem slot16 (e : Boundary r b s q) :
    read (write (wipeMem b s q) (link s) (b+143)) (frame s+80) = 0 := by
  refine (readLink e 80 (by decide) _).trans ?_
  unfold wipeMem descriptor
  refine (readDisjoint (a:=frame s) 80 88 (by decide) (by decide) (by decide) _).trans ?_
  exact stored _ _ _

theorem slot24 (e : Boundary r b s q) :
    read (write (wipeMem b s q) (link s) (b+143)) (frame s+88) = word (bytes q) := by
  refine (readLink e 88 (by decide) _).trans ?_
  unfold wipeMem descriptor
  exact stored _ _ _

end Libp2p.GossipPeerUp.X86_64
