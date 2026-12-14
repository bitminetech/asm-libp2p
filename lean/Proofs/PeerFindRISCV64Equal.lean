import Proofs.PeerFindRISCV64Public

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {a : Args} {ra : Address} {s t : Machine}

theorem ABI.peers (h : ABI l s t a.top ra) (ps : List Peer)
    (safe : SafeBatch l.p l.base l.protectedData ps) : ABI l s (applyPeers t ps) a.top ra := by
  have same := applyPeers_regs t ps
  refine ⟨by rw [same,h.pc],(G.x1.same same).trans h.link,(G.x2.same same).trans h.stack,
    fun k hk => ((savedReg k).same same).trans (h.restored k hk),?_⟩
  have old := h.stable
  clear same h
  induction ps generalizing t with
  | nil => exact old
  | cons peer rest ih =>
    rw [Copy.RISCV64.applyPeers_cons]
    exact ih (fun w hw => safe w (List.mem_cons_of_mem _ hw))
      (old.peer peer (safe peer (by simp)).ordinary)

theorem concurrency : ConcurrencyClaim := by
  intro l a ra id es s h
  obtain ⟨t,⟨path,_,_⟩,_,abi,status,value⟩ := serial h
  refine ⟨t,_,path.observed,⟨status,value⟩,abi,?_⟩
  intro groups size safe
  refine ⟨path.scheduled groups size safe,⟨(G.x10.same (applyPeers_regs _ _)).trans status,?_⟩,
    abi.peers _ safe⟩
  obtain ⟨r,hr,span,_⟩ := h.output.within
  have member : r ∈ l.protectedData := List.mem_append_right _ hr
  exact (safe.load (s := t) member span).trans value

theorem termination : TerminationClaim := by
  intro l a ra id es s h
  obtain ⟨t,⟨path,_,bound⟩,_,abi,_⟩ := serial h
  exact ⟨t,_,path.observed,abi.pc,bound⟩

theorem preserve {addr : Address} {n : Nat}
    (frame : Frame l.p l.writes s t) (loan : PrivateInput l addr n) :
    Preserves l s t addr n := fun i hi => frame.view_outside _ (loan i hi)

set_option maxHeartbeats 1600000 in
theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro l a ra id es s h
    obtain ⟨t,⟨path,_,_⟩,_,_,result⟩ := serial h
    exact ⟨t,_,path.observed,result⟩
  abi := by
    intro l a ra id es s h
    obtain ⟨t,⟨path,_,_⟩,_,abi,_⟩ := serial h
    exact ⟨t,_,path.observed,abi⟩
  memorySafety := by
    intro l a ra id es s h
    obtain ⟨t,⟨path,confined,_⟩,frame,_⟩ := serial h
    exact ⟨t,_,path.observed,confined,frame,preserve frame h.stateLoan,
      preserve frame h.input.apart,preserve frame h.length.apart⟩
  termination := termination
  concurrency := concurrency
  publicTrace := publicTrace
  disclosure := by
    intro l a ra id es s h
    obtain ⟨t,⟨path,_,_⟩,frame,abi,result⟩ := serial h
    exact ⟨t,_,path.observed,result,frame,abi⟩
  timing := ⟨by decide +kernel,ByteComparison.RISCV64.equal.timing.1,
    ByteEquality.RISCV64.equal.timing.1,termination⟩
  effects := by
    intro l a ra id es s h
    obtain ⟨t,⟨path,_,_⟩,frame,_⟩ := serial h
    exact ⟨t,_,path.observed,frame,frame.stable.effects,frame.stable.tags,frame.stable.choices⟩

#print axioms equal

end Libp2p.PeerFind.RISCV64
