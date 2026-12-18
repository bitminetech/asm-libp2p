import Proofs.MplexEmitRISCV64Receipt
import Proofs.MplexEmitRISCV64Applied
import Models.MplexEmitRISCV64Contract
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

variable {c : Call} {p : Mapping} {s u t : Machine}

theorem bridge (entry : Boundary c p s)
    {e : Edge} {rs : List Record} {job : Job}
    (path : Prefix c.q c.initial rs e.src) (ok : e.ok c.q) (called : e.job c.q = some job)
    (h : PreCall c p s rs e (c.instanceAt e job) u) :
    ∃ t, Child p (c.instanceAt e job) u t ∧
      Back p (c.instanceAt e job) u t ∧
      Agree p c.working u t ∧
      reply (c.instanceAt e job) (loadWord p t) (p.view t).byteAt ∧
      Agree p c.scratch (model c p s (rs ++ e.work c.q) (e.dst c.q)) t := by
  obtain ⟨trusted,space,loan⟩ := entry.loader rs e job path ok called u h
  obtain ⟨_,_,args,input,same⟩ := h
  obtain ⟨t,child,back,mem⟩ := invoke args input trusted
  have edits := childWrites child mem space
  have publicState := applied child loan same mem
  have answer := received child loan input mem
  refine ⟨t,child,back,edits,answer,?_⟩
  have eq := updateAt (a:=c.buffers) (b:=c.base)
    (back:=resume c.base e.op) (stack:=c.frame) (wr:=writer p c.buffers)
    e rs s job called
  unfold model
  rw [← eq]
  exact publicState

end Libp2p.MplexEmit.RISCV64
