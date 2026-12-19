import Proofs.ScoreMeshLeaveRISCV64Storage
import Proofs.ScoreMeshLeaveRISCV64Decision

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

def deficit (c : Call) := Binary64.rvSub c.q.threshold c.q.deliveries
def differenceFlags (c : Call) (s : Machine) := raised (controls s) (addFlags (deficit c).2)
def squareFlags (c : Call) (s : Machine) :=
  raised (differenceFlags c s) (productFlags (deficit c).1)

structure Prepared (c : Call) (p : Mapping) (s t : Machine) : Prop where
  entry : Decay.RISCV64.Entry c.child p t
  stable : Stable p s t
  stack : t.regs.get? .x2 = some c.frame
  mem : t.mem = (args c p s (deficit c).1).mem
  ctl : controls t = differenceFlags c s

theorem transfer (e : Boundary c p s)
    (h : At c p s t 145 (args c p s (deficit c).1) (differenceFlags c s))
    (a : t.regs.get? .x10 = some (c.frame+0#64))
    (b : t.regs.get? .x11 = some (c.frame+8#64))
    (k : t.regs.get? .x12 = some (c.frame+16#64)) :
    ∃ u, Segment c.base c.caller t [event c.base 145] u ∧ Prepared c p s u := by
  obtain ⟨edge,stable⟩ := transferSquare e h.live
  let u := enterSquare c.base t
  have sp : u.regs.get? .x2 = some c.frame := (enterSquare_other _ _ _ (by decide) (by decide) (by decide)).trans h.sp
  have mem : u.mem = (args c p s (deficit c).1).mem := h.mem
  have text := keepChild e ((argFrame e _).same mem)
  refine ⟨u,edge (.done _),e.square u stable text (read_put _ _ _) ?_ sp ?_ ?_ ?_,stable,sp,mem,?_⟩
  · unfold u enterSquare
    rw [read_put_other _ _ _ _ (by decide),read_put,linkSquare]
    rfl
  · rw [BitVec.add_zero] at a
    exact (enterSquare_other _ _ _ (by decide) (by decide) (by decide)).trans a
  · exact (enterSquare_other _ _ _ (by decide) (by decide) (by decide)).trans b
  · exact (enterSquare_other _ _ _ (by decide) (by decide) (by decide)).trans k
  · rw [← h.ctl,controls,controls,enterSquare_other _ _ _ (by decide) (by decide) (by decide),
      enterSquare_other _ _ _ (by decide) (by decide) (by decide)]

theorem prepare (c : Call) :
    ∃ xs, Bounded c 409 xs ∧ ∀ {p s t}, Boundary c p s → Operands c p s t 35 →
      ∃ u, Segment c.base c.caller t xs u ∧ Prepared c p s u := by
  obtain ⟨xs,bound,add⟩ := loop c c.q.threshold (c.q.deliveries ^^^ (1#64 <<< (63 : Nat)))
  have jump : Bounded c 1 [event c.base 145] := ⟨Nat.le_refl _,safeEvent (emptySafe c) _⟩
  refine ⟨_,((((setUpTraceBound c).append bound).append
    (firstPassTraceBound c)).append (argumentsTraceBound c)).append jump,?_⟩
  intro p s t e ops
  obtain ⟨h,cx,x,y⟩ := ops
  obtain ⟨v,start,k,_,a,b,first⟩ := setUp e h cx x y
  obtain ⟨w,mid,l,value,_,pass⟩ := add e k a b
  obtain ⟨r,next,j,d⟩ := firstPass e l (pass.trans first) value rfl
  obtain ⟨m,last,ready,one,two,three⟩ := arguments e j d
  obtain ⟨u,call,out⟩ := transfer e ready one two three
  exact ⟨u,(((start.append mid).append next).append last).append call,out⟩

theorem Prepared.inputs (h : Prepared c p s t) (e : Boundary c p s) :
    loadWord p t c.frame = (deficit c).1 ∧ loadWord p t (c.frame+8) = (deficit c).1 ∧
    loadWord p t (c.frame+16) = 0 := by
  rw [sameRead _ h.mem]
  exact argValues e _

end Libp2p.ScoreMeshLeave.RISCV64
