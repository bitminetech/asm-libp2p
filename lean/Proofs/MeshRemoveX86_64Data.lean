import Proofs.MeshRemoveX86_64Called
import Proofs.ScoreMeshLeaveX86_64Equal
import Proofs.HeapFreeX86_64Memory
namespace Libp2p.MeshRemove.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5100000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




variable {m n : Mem}

def scored (b : Word) (s : Cpu) (q : Request) :=
  ScoreMeshLeave.applyUpdate .x86_64 q.departure write (ptr s) (spills b s)
def cleared (b : Word) (s : Cpu) (q : Request) :=
  write (scored b s q) (ptr s) (remaining q)

theorem stableScore (b : Word) (s : Cpu) (q : Request) :
    Stable (AtByte (failure s) 8) (spills b s) (scored b s q) := by
  unfold scored ScoreMeshLeave.applyUpdate
  split
  · exact changed (unchanged _ _) _ _ (fun _ h => h)
  · exact unchanged _ _

theorem stableClear (b : Word) (s : Cpu) (q : Request) :
    Stable (AtByte (ptr s) 64) (spills b s) (cleared b s q) :=
  changed (widen (stableScore b s q) (fun _ h => subrange 40 (by decide) h))
    _ _ (fun _ h => cell0 h)

theorem phase1 (b : Word) (s : Cpu) (q : Request) :
    Stable (edits s) (spills b s) (scored b s q) :=
  widen (stableScore b s q) (fun _ => Or.inl)

theorem phase2 (b : Word) (s : Cpu) (q : Request) :
    Stable (edits s) (spills b s) (cleared b s q) :=
  changed (phase1 b s q) _ _ (fun _ h => .inr (.inl h))

theorem equation (b : Word) (s : Cpu) (q : Request) :
    result b s q = write (cleared b s q) (count s) (q.mesh-1) := by
  simp only [result,update,reference,ScoreMeshLeave.reference,cleared,count,scored]

theorem phase3 (b : Word) (s : Cpu) (q : Request) :
    Stable (edits s) (spills b s) (result b s q) := by
  rw [equation]
  exact changed (phase2 b s q) (count s) (q.mesh-1) (fun _ h => .inr (.inr h))

theorem full (h : Stable (edits s) (spills b s) m) :
    Stable (owned s) s.mem m :=
  thenWrite (widen (spilled b s) (fun _ => Or.inl)) (widen h (fun _ => Or.inr))

theorem memberRead (e : Boundary r b s q) :
    read (scored b s q) (ptr s) = q.departure.member := by
  refine Eq.trans (kept (stableScore b s q) ?_) (Eq.trans (kept (spilled b s) ?_) e.fields.fields.member)
  · intro a ha
    exact apart (p:=ptr s) (i:=0) (j:=40) (by decide) (by decide) (by decide)
      (by simpa [word] using ha)
  · exact fun a ha hl => separate e hl (.inr (.inl ha))

theorem countRead (e : Boundary r b s q) :
    read (cleared b s q) (count s) = q.mesh := by
  refine Eq.trans (kept (stableClear b s q) e.disjoint)
    (Eq.trans (kept (spilled b s) ?_) e.fields.count)
  exact fun a ha hl => separate e hl (.inr (.inr ha))


theorem pop1 (e : Boundary r b s q) (st : Stable (edits s) (spills b s) m) :
    read m (frame s+8) = ptr s := by
  refine Eq.trans (kept st (fun a h => separate e (stackRange (j:=8) (by decide) h))) ?_
  unfold peek spills
  refine Eq.trans (freshWord (y:=frame s) _ ?_) ?_
  · intro a ha hb
    exact apart (p:=frame s) (i:=8) (j:=0) (by decide) (by decide) (by decide) ha (by simpa [word] using hb)

  refine Eq.trans (freshWord (y:=frame s+16) _ ?_) ?_
  · intro a ha
    exact apart (p:=frame s) (i:=8) (j:=16) (by decide) (by decide) (by decide) ha
  exact readStored _ _ _

theorem pop2 (e : Boundary r b s q) (st : Stable (edits s) (spills b s) m) :
    read m (frame s+16) = arg s := by
  refine Eq.trans (kept st (fun a h => separate e (stackRange (j:=16) (by decide) h))) ?_
  unfold peek spills
  refine Eq.trans (freshWord (y:=frame s) _ ?_) ?_
  · intro a ha hb
    exact apart (p:=frame s) (i:=16) (j:=0) (by decide) (by decide) (by decide) ha (by simpa [word] using hb)
  exact readStored _ _ _

theorem preservedRet (e : Boundary r b s q) :
    read (result b s q) s.regs.rsp = ret s :=
  kept (full (phase3 b s q)) (fun a ha h => (e.separate a h).2.2.1 (asRegion.mp ha))

end Libp2p.MeshRemove.X86_64
