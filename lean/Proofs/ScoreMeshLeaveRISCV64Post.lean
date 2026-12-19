import Proofs.ScoreMeshLeaveRISCV64Prepare

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

def Resumed (c : Call) (p : Mapping) (s t : Machine) :=
  At c p s t 146 (squared c p s (deficit c).1) (squareFlags c s)

theorem resume (e : Boundary c p s) (h : Prepared c p s t) :
    ∃ u, Decay.RISCV64.Run c.child p t u ∧ Resumed c p s u := by
  obtain ⟨a,b,k⟩ := h.inputs e
  obtain ⟨u,run,st,pc,sp,mem,fc⟩ := invoke h.stable h.entry a b k
  rw [h.ctl] at fc
  have done : u.mem = (squared c p s (deficit c).1).mem := mem.trans (storeEq h.mem _ _ _)
  have rom := keepImage e ((squareFrame e _).same done) (fun _ inside => .inl inside)
  exact ⟨u,run,⟨st,rom,pc⟩,sp.trans h.stack,done,fc⟩

theorem finishPenalty (c : Call) (on : charge .riscv64 c.q) :
    ∃ xs, Bounded c 408 xs ∧ ∀ {p s t}, Boundary c p s → Resumed c p s t →
      ∃ u, Segment c.base c.caller t xs u ∧ ABI c p s u ∧ Value c p s u := by
  let d := (deficit c).1
  obtain ⟨xs,bound,add⟩ := loop c (product d) c.q.failure
  refine ⟨_,((((reloadTraceBound c).append bound).append (lastPassTraceBound c)).append
    (writeBackTraceBound c)).append (epilogueBound c),?_⟩
  intro p s t e h
  have frame := squareFrame e d
  obtain ⟨px,cx,ra⟩ := squareValues e d
  have fx := (Frame.read e frame (a:=c.cell+40) rfl).trans e.inputs.failure
  obtain ⟨v,start,k,cell,a,b,pass⟩ := reload e cx px fx h
  obtain ⟨w,mid,l,value,cell',pass'⟩ := add e k a b
  obtain ⟨r,next,j,cell'',updatedWord⟩ := lastPass e l (pass'.trans pass) (cell'.trans cell) value rfl
  obtain ⟨m,commit,exit⟩ := writeBack e j cell'' updatedWord
  let value := (Binary64.rvAdd (product d) c.q.failure).1
  have ready : loadWord p (storeWord p (squared c p s d) (c.cell+40) value) (c.frame+40) = c.caller :=
    (away e (.inr rfl) (canRead (.inl (.inr (.inr (.inr (.inr rfl))))))
      (apart e rfl (.inr (.inr (.inr (.inr rfl))))) _).trans ra
  obtain ⟨u,last,abi,mem,zero,ctl⟩ := finishCall e ready exit
  refine ⟨u,(((start.append mid).append next).append commit).append last,abi,?_,zero,?_⟩
  · rw [result,applyUpdate,if_pos on,reference,if_pos on]
    exact (Frame.set frame (c.cell+40) value).same mem
  · rw [finalFlags,if_pos on,penaltyFlags]
    rw [squareValue]
    exact ctl

theorem finishSkip (e : Boundary c p s) (off : ¬charge .riscv64 c.q)
    (h : At c p s t 155 (saved c p s) (finalFlags c s)) :
    ∃ u, Segment c.base c.caller t (epilogue c) u ∧ ABI c p s u ∧ Value c p s u := by
  obtain ⟨u,last,abi,mem,zero,ctl⟩ := finishCall e (savedLink e) h
  refine ⟨u,last,abi,?_,zero,ctl⟩
  rw [result,applyUpdate,if_neg off]
  exact (savedFrame e).same mem

end Libp2p.ScoreMeshLeave.RISCV64
