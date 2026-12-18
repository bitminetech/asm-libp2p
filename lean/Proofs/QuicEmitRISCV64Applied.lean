import Proofs.QuicEmitRISCV64Receipt
import Proofs.QuicEmitReceipts
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem Agree.ram {p : Mapping} {P : Word → Prop} {m n t : Machine}
    (h : Agree p P m n) (eq : t.mem = n.mem) : Agree p P m t := by
  intro x hx
  rw [eq]
  exact h _ hx

theorem Loan.privateWord {p : Mapping} {P : Word → Prop} {x : Word} (loan : Loan p P x) :
    Private p P x := privateOf loan.1 loan.2

theorem applied {p : Mapping} {s t : Machine} {P : Word → Prop} {v : Invocation} {m : Machine}
    (child : Child p v s t) (loan : Borrowed p P v s)
    (same : Agree p P m s) (mem : ResultMemory p v s t) :
    Agree p P (updated (writer p v.buffers) v m) t := by
  obtain ⟨args,_,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with

  | reset r =>
    let c := qresetCall ⟨base,back,stack,a,q,.reset r⟩ r
    exact (resetAgreement s a c same (fun j hj => Loan.privateWord (loan j hj))).ram mem
  | reserve r =>
    let c := qeventCall ⟨base,back,stack,a,q,.reserve r⟩ r
    exact (reserveAgreement s a c same (Loan.privateWord loan)).ram mem
  | handle =>
    exact handleAgreement _ _ _ same mem.2 loan.1 loan.2.1
  | room hd =>
    exact (same.localStore (Loan.privateWord loan)
      (ShellRoom.RISCV64.resultWord p s (a.events q))).ram mem
  | consume res part =>
    let c := chunk_takeCall ⟨base,back,stack,a,q,.consume res part⟩ res part
    refine (takeAgreement s a c rfl rfl same (Loan.privateWord loan.1) ?_).ram mem
    intro j hj
    exact congrArg (fun o : Option (BitVec 8) => o.getD 0) (same _ (loan.2 j hj)).symm

end Libp2p.QuicEmit.RISCV64
