import Proofs.HeapAllocX86_64Memory
import Proofs.GossipPeerUpX86_64Memory
namespace Libp2p.GossipPeerUp.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem live_iff {pc : Word} : Live s t pc ↔
    t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ Kept s t :=
  ⟨fun h => ⟨h.pc,h.running,h.sp,h.regs⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩



theorem peerRange (v : Valid q) : (peer q).toNat + 184 ≤ q.extent ∧ 2008 ≤ q.extent := by
  obtain ⟨_,lo,inside⟩ := v.size
  have h := v.peer
  have t : (peer q).toNat ≤ q.peers + q.index * 184 := by
    simp only [peer,word,BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  omega

theorem peerEq (q : Request) : word q.peers + word q.index * 184 = peer q := by
  simp [word,peer,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem connEq (q : Request) :
    word q.stream.table.connections + word q.stream.table.owner * 1680 = conn q := by
  simp [word,conn,StreamOpen.conn,StreamOpen.create,StreamNew.conn,StreamNew.word,
    BitVec.ofNat_add,BitVec.ofNat_mul]

theorem bytesEq (q : Request) : word q.width * 48 = word (bytes q) := by
  simp [word,bytes,DwRing.recordSize,BitVec.ofNat_mul]

theorem rowEq (x y : Word) (i : Nat) : x+word (y.toNat + i) = x+y+word i := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem peerAccess (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ 184) :
    r.read (ptr s+peer q+word i) 8 ∧ r.write (ptr s+peer q+word i) 8 := by
  rw [← rowEq]
  exact e.stateRights _ (by have := peerRange e.valid; omega)

theorem peerWithin (v : Valid q) (i : Nat) (hi : i+8 ≤ 184) {x : Word}
    (h : Region (ptr s+peer q+word i) 8 x) : Region (ptr s) q.extent x := by
  rw [← rowEq] at h
  exact sub _ (by have := peerRange v; omega) h

theorem initIndex (e : Boundary r b s q) :
    read (inputs s) (arg s) = word q.index := by
  rw [← e.fields.index]
  have st : Stable (owned s q) s.mem (inputs s) :=
    weaken (inputsAll s) (fun _ h => .inl (.inl h))
  exact st.read (fun _ h g => (e.separate _ g).2.1 h)
theorem initPeers (e : Boundary r b s q) : read (inputs s) (ptr s+1328) = word q.peers :=
  (readFixed e 1328 (by have := peerRange e.valid; omega) (inputsAll s)).trans e.fields.peers

theorem resetOne (e : Boundary r b s q) : Stable (Rest s q) (saved s q)
    (write (saved s q) (ptr s+peer q+168) 0) :=
  wrote (self (Rest s q) (saved s q)) (p:=ptr s+peer q+168) (v:=0)
    (fun _ h => .inr (.inr (.inl (peerWithin (s:=s) e.valid 168 (by decide) h))) )

theorem resetBoth (e : Boundary r b s q) : Stable (Rest s q) (saved s q) (lookupMem s q) := by
  unfold lookupMem reset
  exact wrote (resetOne e) (p:=ptr s+peer q+176) (v:=0)
    (fun _ h => .inr (.inr (.inl (peerWithin (s:=s) e.valid 176 (by decide) h))) )

end Libp2p.GossipPeerUp.X86_64
