import Models.MplexEmitRISCV64Space
import Proofs.MplexEmitRISCV64Invoke
import Proofs.MplexEmitRISCV64Transfer
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

attribute [local instance] placement

theorem childWrites {p : Mapping} {v : Invocation} {s t : Machine} {P : Word → Prop}
    (h : Child p v s t) (mem : ResultMemory p v s t) (space : Space p P v s) :
    Agree p P s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  obtain ⟨args,input,entry,run⟩ := h
  cases job with
  | header val =>
    intro x hx
    apply mem.2.2
    intro region inside
    rintro ⟨a,ha,eq⟩
    rcases List.mem_cons.mp inside with rfl | rest
    · exact hx a (space a (.inl ha)) eq.symm
    · have isOut := List.mem_singleton.mp rest
      subst region
      exact hx a (space a (.inr ha)) eq.symm
  | consume res val =>
    obtain ⟨y,yRun,out,_⟩ := ChunkTake.RISCV64.equal.memorySafety _ _ _ entry
    have h : Child p ⟨b,back,stack,buf,q,.consume res val⟩ s t := ⟨args,input,entry,run⟩
    have ey := childUnique h ⟨args,input,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a ha => hx a (space a ha))

end Libp2p.MplexEmit.RISCV64
