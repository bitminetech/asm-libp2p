import Proofs.YamuxEmitReceipts
import Models.YamuxEmitRISCV64Loan
import Proofs.YamuxEmitRISCV64Space
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem sameLoad {p : Mapping} {s t : Machine} (h : t.mem = s.mem) (x : Word) :
    ChunkTake.RISCV64.loadWord p t x = ChunkTake.RISCV64.loadWord p s x :=
  congrFun (ChunkTake.RISCV64.sameRead p h) x

theorem received {p : Mapping} {s t : Machine} {P : Word → Prop} {v : Invocation}
    (child : Child p v s t) (loan : Borrowed p P v s)
    (input : packed v (ChunkTake.RISCV64.loadWord p s) v.buffers.args)
    (mem : ResultMemory p v s t) :
    reply v ((ChunkTake.RISCV64.loadWord p) t) (p.view t).byteAt := by
  obtain ⟨args,entry,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨kind,flags,id,len⟩ := input
    intro j hj
    have eq := mem.1 j hj
    unfold ChunkTake.RISCV64.loadWord at kind flags id len
    simp only [YamuxHeader.RISCV64.referenceBytes,headerArgs,kind,flags,id,len] at eq
    exact eq
  | consume pos part =>
    change ChunkTake.RISCV64.loadWord p t (a.args+8) = ChunkTake.count part
    let c := chunk_takeCall ⟨base,back,stack,a,q,.consume pos part⟩ pos part
    have m : t.mem = (ChunkTake.RISCV64.result c p s).mem := mem
    rw [sameLoad m]
    unfold ChunkTake.RISCV64.result
    refine countSlot (arg:=c.input) (fun n v => MplexHeader.RISCV64.mapped_saved_word _ _ _ _ loan.1)
      (fun x hx n v => MplexHeader.RISCV64.mapped_outside_word _ _ _ _ _ ?_) (fun _ => rfl)
    intro i hi j hj
    have cont : p.physical (c.input+8+BitVec.ofNat 64 i) = p.physical (c.input+8)+word i := loan.1 i hi
    rw [cont]
    exact loan.2.1 x hx i hi j hj

end Libp2p.YamuxEmit.RISCV64
