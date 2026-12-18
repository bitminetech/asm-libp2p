import Proofs.QuicEmitRISCV64Applied
import Models.QuicEmitRISCV64Contract
import Proofs.QuicEmitRISCV64Frame
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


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
      reply (c.instanceAt e job) (loadWord p t) ((third (c.instanceAt e job)).getD 0) ∧
      Agree p c.scratch (model c p s (rs ++ e.work c.q) (e.dst c.q)) t := by
  obtain ⟨trusted,space,loan⟩ := entry.loader rs e job path ok called u h
  obtain ⟨_,_,args,_,same⟩ := h
  obtain ⟨t,child,back,mem⟩ := invoke args trusted
  have edits := childWrites child space
  have publicState := applied child loan same mem
  have answer := received child loan mem
  refine ⟨t,child,back,edits,answer,?_⟩
  have ready : Ready c.q e.cursor := by
    have sameCursor : e.src.cursor = e.cursor := by obtain ⟨op,_⟩ := e; cases op <;> rfl
    rw [← sameCursor]
    exact entry.valid _ _ path
  have eq := updateAt (a:=c.buffers) (b:=c.base)
    (back:=resume c.base e.op) (stack:=c.frame) (wr:=writer p c.buffers)
    e rs s job called ok ready
  unfold model
  rw [← eq]
  exact publicState

end Libp2p.QuicEmit.RISCV64
