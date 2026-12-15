import Models.OnStreamResetX86_64Run
import Proofs.OnStreamResetReference
import Proofs.OnStreamResetX86_64Segments
import Proofs.StreamResetX86_64Equal

namespace Libp2p.OnStreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem slotEq (s : Cpu) : frame s = bottom s + 40 := by unfold bottom link; bv_omega
theorem linkEq (s : Cpu) : link s = bottom s + 32 := by unfold bottom; bv_omega

theorem top {x : Val} (h : Region (frame s) 8 x) : localBytes s x := by
  rw [slotEq] at h
  exact asRegion.mp (subrange 40 (by decide) (asRegion.mpr h))

theorem low {x : Val} (h : Region (link s) 8 x) : localBytes s x := by
  rw [linkEq] at h
  exact asRegion.mp (subrange 32 (by decide) (asRegion.mpr h))

def first (s : Cpu) (q : Request) := write s.mem (frame s) (word (OnStreamClose.slot q.row))
theorem firstStable (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (first s q) := by
  unfold first write
  exact Stable.word (m:=s.mem) (n:=s.mem) (p:=frame s) (v:=word (OnStreamClose.slot q.row))
    (fun _ _ => rfl) (fun _ h => top h)

theorem stageStable (b : Val) (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (staged b s q) := by
  unfold staged write
  exact (firstStable s q).word (p:=link s) (v:=b+87) (fun _ h => low h)

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩


end Libp2p.OnStreamReset.X86_64
