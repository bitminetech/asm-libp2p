import Proofs.QuicStreamResetX86_64Key
import Proofs.QuicStreamResetX86_64Index
import Proofs.QuicStreamResetX86_64Dead
import Proofs.QuicStreamResetX86_64Stale
import Proofs.QuicStreamResetX86_64Full
import Proofs.QuicStreamResetX86_64Reset
import Proofs.StreamKillX86_64Equal
namespace Libp2p.QuicStreamReset.X86_64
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
  by_cases key : q.key < q.count
  · by_cases index : q.index < q.count
    · by_cases live : q.live = 0
      · exact pathDead e key index live
      by_cases id : q.id = q.event.stream
      · by_cases fit : space q < 56
        · exact pathFull e key index live id fit
        exact pathReset e key index live id fit
      exact pathStale e key index live id
    exact pathIndex e key index
  exact pathKey e key

theorem changes (e : Boundary r b s q) : Stable (owned s q) s.mem (pending s q) := by
  unfold pending notify
  split
  · exact initial s q
  · rename_i fit
    exact (eventWrites e fit).2.2.2.2.2

theorem linkedStable (e : Boundary r b s q) : Stable (owned s q) s.mem (linked b s q) := by
  unfold linked write
  refine (changes e).word (p:=frame s) (v:=b+142) ?_
  intro a h
  exact .inl (asRegion.mp (subrange 0 (by decide : 0+8 ≤ 16) (by simpa using asRegion.mpr h)))

theorem guardFrame (e : Boundary r b s q) (hit : matched q) (sp : u.regs.rsp = frame s) (p : ptr u = ptr s)
    (d : actions u = actions s) (mem : u.mem = linked b s q) (foot : StreamKill.X86_64.Footprint u t q.kill) :
    Stable (owned s q) s.mem t.mem := by
  intro a ha
  have out : ¬StreamKill.X86_64.owned u q.kill a := by
    intro h
    change Region (u.regs.rsp-8-8) 16 a ∨ Region (actions u) q.kill.failure.extent a ∨
      Region (ptr u) q.kill.free.extent a ∨ Region (u.regs.rsp-8-8-64) 64 a at h
    rw [sp,p,d] at h
    apply ha
    right
    rcases h with x|x|x|x
    · right; right
      apply asRegion.mp
      apply subrange 64 (by decide : 64+16 ≤ 80)
      simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using asRegion.mpr x
    · exact .inl x
    · obtain ⟨j,hj,eq⟩ := x
      exact .inr (.inl ⟨j,Nat.lt_of_lt_of_le hj (Nat.le_trans (e.valid.beforeEvents hit)
        (Nat.le_trans (Nat.le_add_right _ _) e.valid.bound)),eq⟩)
    · right; right
      apply asRegion.mp
      apply subrange 0 (by decide : 0+64 ≤ 80)
      simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using asRegion.mpr x
  rw [foot a out,mem]
  exact linkedStable e _ ha

end Libp2p.QuicStreamReset.X86_64
