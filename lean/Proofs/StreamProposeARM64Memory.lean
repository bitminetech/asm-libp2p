import Proofs.GsProposalARM64Equal
import Proofs.StreamMsOutARM64Equal
import Proofs.StreamMsProtoARM64Equal
import Proofs.StreamProposeARM64Segments
namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}
open StreamQueue (Bytes Clear)
open StreamQueue.ARM64 (self weaken keep wordStable byteStable)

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




theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => h.2.2.2 _ (fun ha => (e.apart _ ha).2 ⟨j,rfl⟩))

theorem frameAligned (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 := by
  have := e.stackAlignment
  simp [frame,BitVec.toNat_sub]
  omega

theorem localWord (h : Stable (localBytes s) s.mem n) {j : Nat} (hj : j+8 ≤ 64)
    (v : Word) : Stable (localBytes s) s.mem (n.write64 (frame s + word j) v) := by
  apply wordStable h
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨⟨j + i,by omega⟩,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem savedStable (s : State) : Stable (localBytes s) s.mem (saved s) := by
  have h := localWord (s:=s) (self _ _) (j:=0) (by decide) (s.readReg64 .x29)
  simpa [saved,word] using localWord h (j:=8) (by decide) (s.readReg64 .lr)

theorem readApart (m : Memory) (a : Word) (i j : Nat) (diff : i+8 ≤ j) (bound : j ≤ 64)
    (v : Word) :
    (m.write64 (a+word j) v).read64 (a+word i) = m.read64 (a+word i) := by
  apply keep (wordStable (self (Bytes (a+word j) 8) m) (fun _ x => x))
  rintro k hk ⟨l,hl,eq⟩
  simp only [word,BitVec.add_assoc] at eq
  have same := congrArg BitVec.toNat eq
  simp [BitVec.toNat_add] at same
  omega

theorem restore (s : State) :
    (saved s).read64 (frame s) = s.readReg64 .x29 ∧
    (saved s).read64 (frame s+8) = s.readReg64 .lr := by
  have g := readApart (s.mem.write64 (frame s) (s.readReg64 .x29)) (frame s) 0 8
    (by decide) (by decide) (s.readReg64 .lr)
  exact ⟨by simpa [word,saved,readWordWrite] using g,readWordWrite _ _ _⟩

theorem smallReg {i j : BitVec 5} (hi : 16 ≤ i.toNat) (hj : j.toNat < 16) : i ≠ j :=
  fun h => by rw [h] at hi; omega


theorem pairStable (s : State) (q : Request) : Stable (localBytes s) s.mem (pair s q) :=
  localWord (localWord (savedStable s) (j:=16) (by decide) _) (j:=24) (by decide) _
theorem widenLocal {q : Request} (h : Stable (localBytes s) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => .inl x)


theorem spillStable (b : Word) (s : State) (q : Request) : Stable (localBytes s) s.mem (spill b s q) :=
  pairStable s q

theorem encodedStable (b : Word) (s : State) (q : Request) : Stable (localBytes s) s.mem (encoded b s q) := by
  unfold encoded
  rw [BitVec.add_assoc (frame s)]
  exact localWord (localWord (spillStable b s q) (j:=40) (by decide) _) (j:=48) (by decide) _
theorem headerStable (b : Word) (s : State) (q : Request) : Stable (localBytes s) s.mem (header b s q) :=
  localWord (encodedStable b s q) (j:=32) (by decide) _
theorem appStable (s : State) (q : Request) : Stable (localBytes s) s.mem (application s q) :=
  localWord (pairStable s q) (j:=32) (by decide) _

theorem reads (e : CallBoundary b s q) (m : Memory) (st : Stable (localBytes s) s.mem m)
    (i : Nat) (hi : i+8 ≤ q.heap.extent) :
    m.read64 (ptr s+word i) = s.mem.read64 (ptr s+word i) := by
  apply keep st
  intro j hj
  simpa only [word,StreamQueue.word,BitVec.ofNat_add,BitVec.add_assoc] using e.stateApart (i+j) (by omega)

theorem listValue (e : CallBoundary b s q) :
    (pair s q).read64 (ptr s+word q.stream+288) = word q.proposals := by
  have h := reads e _ (pairStable s q) (q.stream+288) (by have := e.valid.extent; omega)
  rw [word,BitVec.ofNat_add,←BitVec.add_assoc] at h
  exact h.trans e.data.2.1

theorem indexValue (e : CallBoundary b s q) (m : Memory) (st : Stable (localBytes s) s.mem m) :
    m.read64 (ptr s+word q.stream+304) = word q.index := by
  have h := reads e _ st (q.stream+304) e.valid.extent
  rw [word,BitVec.ofNat_add,←BitVec.add_assoc] at h
  exact h.trans e.data.2.2.1

end Libp2p.StreamPropose.ARM64
