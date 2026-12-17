import Proofs.StreamResetX86_64Equal
import Proofs.MuxEndFrameX86_64Segments
import Proofs.MuxEndFrameReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.MuxEndFrame.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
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



theorem saved (e : Boundary r b s q) (p : Val)
    (field : p = arg s+184 ∨ p = conn (ptr s) q+1480 ∨ p = arg s)
    {x : Val} (value : read s.mem p = x) : read (pending s q) p = x := by
  have st : Stable (Region (conn (ptr s) q+1464) 8) s.mem (pending s q) := by
    have same : Stable (Region (conn (ptr s) q+1464) 8) s.mem s.mem := fun _ _ => rfl
    unfold pending detach write
    exact same.word (p:=conn (ptr s) q+1464) (v:= -1) (fun _ h => h)
  exact (st.read (p:=p) (fun _ ha h => e.fieldApart _ h p field ha)).trans value

theorem inState (s : Cpu) {a : Val} {k : Nat} (h : k + 8 ≤ q.extent)
    (ha : Region (ptr s + word k) 8 a) : owned s q a :=
  .inr (.inr (.inl (asRegion.mp (subrange k h (asRegion.mpr ha)))))

theorem changes (e : Boundary r b s q) : Stable (owned s q) s.mem (pending s q) := by
  unfold pending detach write
  refine (initial s q).word (p:=conn (ptr s) q+1464) (v:= -1) ?_
  intro a ha
  apply inState s (k:=q.connection + 1464) (by have := e.valid.bound; omega)
  simpa [conn,word,BitVec.ofNat_add,BitVec.add_assoc] using ha

end Libp2p.MuxEndFrame.X86_64
