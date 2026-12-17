import Proofs.StreamKillX86_64Closed
import Proofs.StreamKillX86_64Hidden
import Proofs.StreamKillX86_64Full
import Proofs.StreamKillX86_64Reset
import Proofs.StreamKillX86_64Other
import Proofs.StreamKillX86_64Remote
import Proofs.StreamKillX86_64Protocol
import Proofs.StreamKillX86_64Short
import Proofs.StreamKillX86_64Failed
import Proofs.StreamKillX86_64Check
namespace Libp2p.StreamKill.X86_64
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
    by_cases closed : flags q &&& 80 = 80
    · exact pathClosed e app quiet closed
    by_cases small : room q < 24
    · exact pathFull e app quiet closed small
    exact pathReset e app quiet closed small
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
  refine (changes e).word (p:=frame s) (v:=b+169) ?_
  intro a h
  exact .inl (asRegion.mp (subrange 0 (by decide : 0+8 ≤ 16) (by simpa using asRegion.mpr h)))

theorem guardFrame (e : Boundary r b s q) (sp : u.regs.rsp = frame s) (p : ptr u = ptr s)
    (mem : u.mem = linked b s q) (foot : StreamFree.X86_64.Footprint u t q.free) :
    Stable (owned s q) s.mem t.mem := by
  intro a ha
  have out : ¬StreamFree.X86_64.owned u q.free a := by
    intro h
    change (Region (u.regs.rsp-24) 24 a ∨ Region (u.regs.rsp-24-8) 8 a) ∨
      Region (ptr u) q.reset.heap.extent a ∨ Region (u.regs.rsp-24-8-32) 32 a at h
    rw [sp,p] at h
    apply ha
    right
    right
    rcases h with (x|x)|x|x
    · right
      apply asRegion.mp
      apply subrange 40 (by decide : 40+24 ≤ 64)
      simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using asRegion.mpr x
    · right
      apply asRegion.mp
      apply subrange 32 (by decide : 32+8 ≤ 64)
      simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using asRegion.mpr x
    · exact .inl x
    · right
      apply asRegion.mp
      apply subrange 0 (by decide : 0+32 ≤ 64)
      simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using asRegion.mpr x
  rw [foot a out,mem]
  exact linkedStable e _ ha

end Libp2p.StreamKill.X86_64
