import Proofs.StreamRemoteFinX86_64Equal
import Proofs.MuxEndFrameX86_64Dead
import Proofs.MuxEndFrameX86_64Plain
import Proofs.MuxEndFrameX86_64Fin
import Proofs.MuxEndFrameX86_64Reset
import Proofs.StreamKillX86_64Equal
namespace Libp2p.MuxEndFrame.X86_64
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
  by_cases live : q.live = 0#64
  · exact pathDead e live
  by_cases rst : q.flags &&& 8#64 = 0#64
  · by_cases fin : q.flags &&& 4#64 = 0#64
    · exact pathPlain e live rst fin
    exact pathFin e live rst fin
  exact pathReset e live rst

theorem linkedStable (e : Boundary r b s q) : Stable (owned s q) s.mem (linked b s q) := by
  unfold linked write
  refine (changes e).word (p:=frame s) (v:=b+100) ?_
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
      exact .inr (.inl ⟨j,Nat.lt_of_lt_of_le hj (Nat.le_of_eq (e.valid.active hit.1).2.2.2),eq⟩)
    · right; right
      apply asRegion.mp
      apply subrange 0 (by decide : 0+64 ≤ 80)
      simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using asRegion.mpr x
  rw [foot a out,mem]
  exact linkedStable e _ ha

theorem finStable (e : Boundary r b s q) : Stable (owned s q) s.mem (finLink b s q) := by
  unfold finLink write
  refine (changes e).word (p:=frame s) (v:=b+93) ?_
  intro a h
  exact .inl (asRegion.mp (subrange 0 (by decide : 0+8 ≤ 16) (by simpa using asRegion.mpr h)))

theorem finArea (e : Boundary r b s q) (h : finish q) (p : ptr u = slot (ptr s) q)
    (d : arg u = actions s) {a : Word} (inside : StreamRemoteFin.X86_64.owned u q.fin a) :
    Region (actions s) q.kill.failure.extent a ∨ Region (ptr s) q.extent a := by
  change Region (ptr u+24) 8 a ∨ Region (arg u+16) 8 a ∨
    (StreamRemoteFin.fits q.fin ∧ (Region (StreamRemoteFin.dest (arg u) q.fin) 8 a ∨
      Region (StreamRemoteFin.dest (arg u) q.fin+8) 8 a ∨ Region (StreamRemoteFin.dest (arg u) q.fin+16) 8 a)) at inside
  rw [p,d] at inside
  have row := e.valid.row h.1
  have header : 24 ≤ q.fin.offset := (e.valid.actions h).header
  have pos : q.fin.offset + q.fin.count ≤ q.fin.extent := (e.valid.actions h).within
  change Region (actions s) q.fin.extent a ∨ _
  rcases inside with z|z|⟨fit,z⟩
  · right
    apply asRegion.mp
    apply subrange (n:=8) (q.kill.reset.slot + 24) (by omega : _ + 8 ≤ q.extent)
    simpa [slot,StreamKill.slot,StreamKill.word,word,BitVec.ofNat_add,BitVec.add_assoc] using asRegion.mpr z
  · left
    exact asRegion.mp (subrange 16 (by omega) (asRegion.mpr z))
  left
  have enough := (StreamRemoteFin.outcome q.fin).2.2.2.2 fit |>.2
  rcases z with z|z|z
  · apply asRegion.mp
    apply subrange (n:=8) (StreamRemoteFin.cursor q.fin + 0) (by omega : _ + 8 ≤ q.fin.extent)
    simpa [StreamRemoteFin.dest,StreamRemoteFin.word,word,BitVec.ofNat_add,BitVec.add_assoc] using asRegion.mpr z
  · apply asRegion.mp
    apply subrange (n:=8) (StreamRemoteFin.cursor q.fin + 8) (by omega : _ + 8 ≤ q.fin.extent)
    simpa [StreamRemoteFin.dest,StreamRemoteFin.word,word,BitVec.ofNat_add,BitVec.add_assoc] using asRegion.mpr z
  · apply asRegion.mp
    apply subrange (n:=8) (StreamRemoteFin.cursor q.fin + 16) (by omega : _ + 8 ≤ q.fin.extent)
    simpa [StreamRemoteFin.dest,StreamRemoteFin.word,word,BitVec.ofNat_add,BitVec.add_assoc] using asRegion.mpr z

theorem guardFin (e : Boundary r b s q) (h : finish q) (p : ptr u = slot (ptr s) q)
    (d : arg u = actions s) (mem : u.mem = finLink b s q) (foot : StreamRemoteFin.X86_64.Footprint u t q.fin) :
    Stable (owned s q) s.mem t.mem := by
  intro a ha
  have out : ¬StreamRemoteFin.X86_64.owned u q.fin a := by
    intro z
    rcases finArea e h p d z with x|x
    · exact ha (.inr (.inl x))
    · exact ha (.inr (.inr (.inl x)))
  rw [foot a out,mem]
  exact finStable e _ ha

end Libp2p.MuxEndFrame.X86_64
