import Proofs.OnOpenStreamX86_64PeerAnswer
import Proofs.OnOpenStreamX86_64PeerStable
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64PeerMemory
namespace Libp2p.OnOpenStream.X86_64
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

theorem lookedSafe (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (spilled s) (looked b s q) := by
  apply chain (savedSafe s q)
  apply weaken (lookupStable b s q)
  rintro x (h|h|h)
  · left
    apply sub (n:=8) 32 (by decide)
    simpa [word,BitVec.add_assoc] using h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))

theorem afterSearch (b : Word) (s : Cpu) (q : Request) :
    Stable (early s) s.mem (looked b s q) := by
  apply chain (starting s)
  apply weaken (lookupStable b s q)
  rintro x (h|h|h)
  · exact .inl (.inl (sub 88 (by decide) h))
  · exact .inl (.inr h)
  · exact .inr h

theorem connectedSafe (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (spilled s) (connected b s q) :=
  packet (lookedSafe b s q) (conn q) 8 (by decide)

theorem initialReason (e : Boundary r b s q) :
    read (looked b s q) (frame s+56) = 6 := by
  have st := lookupStable b s q
  apply Eq.trans _ (stored (spilled s) (frame s+56) 6)
  apply st.read
  intro x h
  have localAddr : localBytes s x := sub 56 (by decide) h
  obtain ⟨j,hj,rfl⟩ := h
  rintro (⟨k,hk,eq⟩|⟨k,hk,eq⟩|h)
  · bv_omega
  · unfold link at eq; bv_omega
  · exact (e.privateStack _ h).1 (.inl localAddr)

theorem beforeAlloc (e : Boundary r b s q) (nz : peer q ≠ 0) :
    read (looked b s q) (ptr s+peer q+8) = word q.stream.table.owner ∧
    read (looked b s q) (ptr s+1296) = word q.stream.table.connections ∧
    read (connected b s q) (ptr s+conn q) = q.connectionHeader := by
  have st := afterSearch b s q
  have st' : Stable (early s) s.mem (connected b s q) :=
    wrote st (p:=frame s+64) (v:=conn q) (fun _ h => .inl (.inl (sub 64 (by decide) h)))
  have hp := (peerRange e.valid nz).2
  have hc := (connRange e.valid nz).2
  have first := earlyRead e st ((peer q).toNat+8) (by omega)
  have last := earlyRead e st' (conn q).toNat (by omega)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at first last
  exact ⟨first.trans (e.fields.owner nz),(earlyRead e st 1296 (by omega)).trans (e.fields.connections nz),
    last.trans (e.fields.phase nz)⟩

end Libp2p.OnOpenStream.X86_64
