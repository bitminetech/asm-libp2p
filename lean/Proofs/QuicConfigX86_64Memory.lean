import Proofs.QuicConfigX86_64Segments
import Proofs.QuicConfigReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.QuicConfig.X86_64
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


def stage (s : Cpu) (q : Request) (j : Nat) :=
  fill write s.regs.rsi q s.mem j

theorem stable (s : Cpu) (q : Request) (j : Nat) (hj : j ≤ 24) :
    Stable (owned s q) s.mem (stage s q j) := by
  induction j with
  | zero => exact initial s q
  | succ j ih =>
    unfold stage
    rw [fill]
    apply (ih (by omega)).word
    intro a h
    exact asRegion.mp (subrange (8*j) (by omega) (asRegion.mpr h))

theorem stageInput (e : Boundary r b s q) (j : Nat) (hj : j ≤ 24) (i : Nat)
    (hi : i % 8 = 0) (span : i < 776) :
    (stage s q j).readSize .q (s.regs.rdi + word i) = q i := by
  have h := stable s q j hj
  have fit : i+8 ≤ 776 := by omega
  refine Eq.trans ?_ (e.fields i hi span)

  apply h.read
  intro a g
  exact e.buffers _ (asRegion.mp (subrange i fit (asRegion.mpr g)))

theorem retRead (e : Boundary r b s q) :
    (stage s q 24).readSize .q s.regs.rsp = ret s :=
  PeerEvict.X86_64.Stable.read (stable s q 24 (by decide))
    (fun _ h g => (e.separate _ g).2.1 h)

end Libp2p.QuicConfig.X86_64
