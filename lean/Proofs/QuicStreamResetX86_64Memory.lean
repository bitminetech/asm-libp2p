import Proofs.StreamResetX86_64Equal
import Proofs.QuicStreamResetX86_64Segments
import Proofs.QuicStreamResetReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.QuicStreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩



theorem initial (s : Cpu) (q : Request) : Stable (owned s q) s.mem s.mem :=
  fun _ _ => rfl



theorem inState (s : Cpu) {a : Val} {k : Nat} (h : k + 8 ≤ q.extent)
    (ha : Region (ptr s + word k) 8 a) : owned s q a :=
  .inr (.inr (.inl (asRegion.mp (subrange k h (asRegion.mpr ha)))))

theorem eventWrites (e : Boundary r b s q) (fit : ¬space q < 56) :
    ImageLoaded b (write s.mem (atList (ptr s) q+16) (used q+32)) ∧
    ImageLoaded b (write (write s.mem (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) ∧
    ImageLoaded b (write (write (write s.mem (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) (dest (ptr s) q+8) (6)) ∧
    ImageLoaded b (write (write (write (write s.mem (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) (dest (ptr s) q+8) (6)) (dest (ptr s) q+16) (q.event.stream)) ∧
    ImageLoaded b (write (write (write (write (write s.mem (atList (ptr s) q+16) (used q+32)) (dest (ptr s) q) (32)) (dest (ptr s) q+8) (6)) (dest (ptr s) q+16) (q.event.stream)) (dest (ptr s) q+24) (0)) ∧
    Stable (owned s q) s.mem (enqueue write (ptr s) q s.mem) := by
  have bound := e.valid.bound
  have enough : (used q).toNat+56 ≤ q.event.header.size.toNat := by
    have h : 24 + (used q).toNat ≤ q.event.header.size.toNat := e.valid.capacity.2.1
    unfold space at fit
    bv_omega
  have st0 := initial s q
  have st1 := st0.word (p:=(atList (ptr s) q+16)) (v:=(used q+32)) (fun _ h => by
    apply inState s (k:=q.events.toNat + 16) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st2 := st1.word (p:=(dest (ptr s) q)) (v:=(32)) (fun _ h => by
    apply inState s (k:=q.events.toNat + (used q).toNat + 24 + 0) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st3 := st2.word (p:=(dest (ptr s) q+8)) (v:=(6)) (fun _ h => by
    apply inState s (k:=q.events.toNat + (used q).toNat + 24 + 8) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st4 := st3.word (p:=(dest (ptr s) q+16)) (v:=(q.event.stream)) (fun _ h => by
    apply inState s (k:=q.events.toNat + (used q).toNat + 24 + 16) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st5 := st4.word (p:=(dest (ptr s) q+24)) (v:=(0)) (fun _ h => by
    apply inState s (k:=q.events.toNat + (used q).toNat + 24 + 24) (by omega)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  exact ⟨loaded e st1,
    loaded e st2,
    loaded e st3,
    loaded e st4,
    loaded e st5,
    st5⟩

end Libp2p.QuicStreamReset.X86_64
