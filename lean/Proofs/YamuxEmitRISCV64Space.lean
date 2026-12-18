import Models.YamuxEmitRISCV64Space
import Proofs.YamuxEmitRISCV64Invoke
import Proofs.YamuxEmitRISCV64Transfer
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

theorem childWrites {p : Mapping} {v : Invocation} {s t : Machine} {P : Word → Prop}
    (h : Child p v s t) (space : Space p P v s) :
    Agree p P s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  obtain ⟨args,entry,run⟩ := h
  cases job with
  | header val =>
    obtain ⟨y,yRun,out,_⟩ := YamuxHeader.RISCV64.equal.memorySafety _ _ _ _ _ entry
    have h : Child p ⟨b,back,stack,buf,q,.header val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    apply out.outside
    rintro ⟨a,ha,eq⟩
    exact hx _ (space a ha) eq.symm
  | consume res val =>
    obtain ⟨y,yRun,out,_⟩ := ChunkTake.RISCV64.equal.memorySafety _ _ _ entry
    have h : Child p ⟨b,back,stack,buf,q,.consume res val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a ha => hx a (space a ha))

end Libp2p.YamuxEmit.RISCV64
