import Proofs.StreamAbortX86_64Hidden
import Proofs.StreamAbortX86_64Full
import Proofs.StreamAbortX86_64Reset
import Proofs.StreamAbortX86_64Other
import Proofs.StreamAbortX86_64Remote
import Proofs.StreamAbortX86_64Protocol
import Proofs.StreamAbortX86_64Short
import Proofs.StreamAbortX86_64Failed
import Proofs.StreamAbortX86_64Check
namespace Libp2p.StreamAbort.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 420000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem check (e : Boundary r b s q) : Check r b s q := by
  by_cases app : q.kind = 3
  · by_cases quiet : flags q &&& 128 = 0
    · exact pathHidden e app quiet
    by_cases small : room q < 24
    · exact pathFull e app quiet small
    exact pathReset e app quiet small
  by_cases zero : q.kind = 0
  · by_cases remote : flags q &&& 1 = 0
    · exact pathRemote e zero remote
    by_cases target : q.target = 3
    · by_cases small : room q < 32
      · exact pathShort e zero remote target small
      exact pathFailed e zero remote target small
    exact pathProtocol e zero remote target
  exact pathOther e app zero

theorem changes (e : Boundary r b s q) : Stable (owned s q) s.mem (pending s q) := by
  unfold pending emit delivery
  cases notice q with
  | silent => exact initial s q
  | reset =>
    by_cases fit : room q < 24 <;> simp only [fit,↓reduceIte]
    · exact initial s q
    · have h := fit
      obtain ⟨_,_,_,_,st⟩ := resetWrites e h
      exact st
  | failed =>
    by_cases fit : room q < 32 <;> simp only [fit,↓reduceIte]
    · exact initial s q
    · have h := fit
      obtain ⟨_,_,_,_,_,st⟩ := failedWrites e h
      exact st

theorem linkedStable (e : Boundary r b s q) : Stable (owned s q) s.mem (linked b s q) := by
  unfold linked write
  refine (changes e).word (p:=frame s) (v:=b+153) ?_
  intro a h
  exact .inl (asRegion.mp (subrange 0 (by decide : 0+8 ≤ 16) (by simpa using asRegion.mpr h)))

theorem guardFrame (e : Boundary r b s q) (sp : u.regs.rsp = frame s) (p : ptr u = ptr s)
    (mem : u.mem = linked b s q) (foot : StreamReset.X86_64.Footprint u t q.reset) :
    Stable (owned s q) s.mem t.mem := by
  intro a ha
  have out : ¬StreamReset.X86_64.owned u q.reset a := by
    change ¬(Region (u.regs.rsp-32) 32 a ∨ Region (ptr u) q.reset.heap.extent a)
    rw [sp,p]
    exact fun h => ha (.inr (.inr h.symm))
  rw [foot a out,mem]
  exact linkedStable e _ ha

end Libp2p.StreamAbort.X86_64
