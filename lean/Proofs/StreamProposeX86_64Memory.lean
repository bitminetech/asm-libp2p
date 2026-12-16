import Proofs.GsProposalX86_64Equal
import Proofs.StreamMsOutX86_64Equal
import Proofs.StreamMsProtoX86_64Equal
import Proofs.StreamProposeX86_64Segments
namespace Libp2p.StreamPropose.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
open StreamQueue (Bytes Clear)
open StreamQueue.X86_64 (self weaken keep wordStable byteStable)

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.apart _ hz).2.1 ⟨i,List.mem_range.mp hi,rfl⟩




theorem localWord (h : Stable (localBytes s) s.mem n) {j : Nat} (hj : j+8 ≤ 80)
    (v : Word) : Stable (localBytes s) s.mem (n.writeSize .q (slot s + word j) v) := by
  apply wordStable h
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨j + i,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩


theorem stackWord (h : Stable (localBytes s) s.mem n) {j : Nat} (hj : j+8 ≤ 72) (v : Word) :
    Stable (localBytes s) s.mem (n.writeSize .q (frame s+word j) v) := by
  have e := localWord h (j:=8+j) (by omega) v
  rwa [word,BitVec.ofNat_add,←BitVec.add_assoc,show slot s + BitVec.ofNat 64 8 = frame s from BitVec.sub_add_cancel _ _] at e

theorem oneStable (s : Cpu) :
    Stable (localBytes s) s.mem (s.mem.writeSize .q (frame s+32) (ptr s)) :=
  stackWord (s:=s) (self _ _) (j:=32) (by decide) _
theorem pairStable (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (pair s q) :=
  stackWord (oneStable s) (j:=40) (by decide) _
theorem spillStable (b : Word) (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (spill b s q) := by
  simpa [word,spill] using localWord (pairStable s q) (j:=0) (by decide) (b+56)

theorem readApart (m : Mem) (a : Word) (i j : Nat) (diff : i+8 ≤ j ∨ j+8 ≤ i) (bound : i+j ≤ 500)
    (v : Word) :
    (m.writeSize .q (a+word j) v).readSize .q (a+word i) = m.readSize .q (a+word i) := by
  apply keep (wordStable (self (Bytes (a+word j) 8) m) (fun _ x => x))
  rintro k hk ⟨l,hl,eq⟩
  simp only [word,BitVec.add_assoc] at eq
  have same := congrArg BitVec.toNat eq
  simp [BitVec.toNat_add] at same
  omega

theorem readCall (m : Mem) (s : Cpu) (i : Nat) (bound : i ≤ 72) (v : Word) :
    (m.writeSize .q (slot s) v).readSize .q (frame s+word i) = m.readSize .q (frame s+word i) := by
  have h := readApart m (slot s) (8 + i) 0 (by omega) (by omega) v
  rw [word,BitVec.ofNat_add,←BitVec.add_assoc,show slot s + BitVec.ofNat 64 8 = frame s from BitVec.sub_add_cancel _ _] at h
  simpa [word] using h

theorem widenLocal {q : Request} (h : Stable (localBytes s) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => .inl x)


theorem encodedStable (b : Word) (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (encoded b s q) := by
  unfold encoded
  rw [BitVec.add_assoc (frame s)]
  exact stackWord (stackWord (spillStable b s q) (j:=56) (by decide) _) (j:=64) (by decide) _
theorem headerStable (b : Word) (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (header b s q) :=
  stackWord (encodedStable b s q) (j:=48) (by decide) _
theorem appStable (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (application s q) :=
  stackWord (pairStable s q) (j:=48) (by decide) _

theorem reads (e : Boundary r b s q) (m : Mem) (st : Stable (localBytes s) s.mem m)
    (i : Nat) (hi : i+8 ≤ q.heap.extent) :
    m.readSize .q (ptr s+word i) = s.mem.readSize .q (ptr s+word i) := by
  apply keep st
  intro j hj
  simpa only [word,StreamQueue.word,BitVec.ofNat_add,BitVec.add_assoc] using e.stateApart (i+j) (by omega)

theorem listValue (e : Boundary r b s q) :
    (pair s q).readSize .q (ptr s+word q.stream+288) = word q.proposals := by
  have h := reads e _ (pairStable s q) (q.stream+288) (by have := e.valid.extent; omega)
  rw [word,BitVec.ofNat_add,←BitVec.add_assoc] at h
  exact h.trans e.data.2.1

theorem indexValue (e : Boundary r b s q) (m : Mem) (st : Stable (localBytes s) s.mem m) :
    m.readSize .q (ptr s+word q.stream+304) = word q.index := by
  have h := reads e _ st (q.stream+304) e.valid.extent
  rw [word,BitVec.ofNat_add,←BitVec.add_assoc] at h
  exact h.trans e.data.2.2.1

end Libp2p.StreamPropose.X86_64
