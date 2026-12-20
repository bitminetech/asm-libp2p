import Proofs.PeerScoreRISCV64Control
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

variable {p : Mapping} {s t : Machine} {c : Call} {status : Word} {ctl : BitVec 32}
  {i j : Fin 166} {f g : File}

theorem Live.sequential (l : Live c p s t i) (e : Boundary c p s) {u : Machine}
    (effect : (executeScalar (siteAt i).scalar f).run (prepared c.base i t) =
        .ok (.Retire_Success (),g) u)
    (next : u.regs.get? .nextPC = some (sequentialTarget c.base i))
    (stable : Stable p s u) (mem : u.mem = t.mem)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := put u .PC (sequentialTarget c.base i)
    EdgeD c i t n f g ∧ Live c p s n j := by
  refine ⟨l.stepD e effect next,stable.put .PC _ rfl,?_,
    (read_put _ _ _).trans (congrArg some (pc_next _ _ _ seq))⟩
  change ImageMapped (p.view u) c.base
  unfold ImageMapped Placement.view
  rw [mem]
  exact l.loaded

def withResult (base : Word) (i : Fin 166) (t : Machine) (d : Destination)
    (ctl : BitVec 32) (status : Word) (ans : BitVec 5 × Word) :=
  put (writeResult d (prepared base i t) ctl status ans) .PC (sequentialTarget base i)

def withValue (base : Word) (i : Fin 166) (t : Machine) (d : Destination)
    (status x : Word) :=
  put (dirty (d.putLow (prepared base i t) x) status) .PC (sequentialTarget base i)

theorem Live.arithmetic (l : Live c p s t i) (e : Boundary c p s) (d : Destination)
    (ans : BitVec 5 × Word)
    (sc : t.regs.get? .fcsr = some ctl) (ms : t.regs.get? .mstatus = some status)
    (op : (executeScalar (siteAt i).scalar f).run (prepared c.base i t) =
        .ok (RETIRE_SUCCESS,Binary64.write f (.Fregidx d.idx) ans.2)
          (writeResult d (prepared c.base i t) ctl status ans))
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := withResult c.base i t d ctl status ans
    EdgeD c i t n f (Binary64.write f (.Fregidx d.idx) ans.2) ∧ Live c p s n j := by
  refine l.sequential e op ?_ ?_ (resultMem _ _ _ _ _) seq
  · rw [resultOther _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact read_put _ _ _
  · exact (l.stable.put .nextPC _ rfl).result
      ((getOther _ _ _ _ (by decide)).trans sc) ((getOther _ _ _ _ (by decide)).trans ms) _ _

theorem Live.value (l : Live c p s t i) (e : Boundary c p s) (d : Destination)
    (x : Word) (ms : t.regs.get? .mstatus = some status)
    (op : (executeScalar (siteAt i).scalar f).run (prepared c.base i t) =
        .ok (RETIRE_SUCCESS,Binary64.write f (.Fregidx d.idx) x)
          (dirty (d.putLow (prepared c.base i t) x) status))
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := withValue c.base i t d status x
    EdgeD c i t n f (Binary64.write f (.Fregidx d.idx) x) ∧ Live c p s n j := by
  refine l.sequential e op ?_ ?_ ?_ seq
  · rw [dirtyOther _ _ (by decide),putLowOther _ _ _ (by decide)]
    exact read_put _ _ _
  · exact (l.stable.put .nextPC _ rfl).commit ((getOther _ _ _ _ (by decide)).trans ms) _ _
  · cases d <;> rfl

end Libp2p.PeerScore.RISCV64
