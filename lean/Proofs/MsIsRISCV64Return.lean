import Proofs.MsIsRISCV64Memory
import Proofs.VarintLengthRISCV64

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites)

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def returned (c : Call) (t : Machine) : Machine :=
  put (put (prepare c.base 23 t) .nextPC c.returnPC) .PC c.returnPC

theorem returnEdge {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (here : AtSite c p s t 23) (link : t.regs.get? .x1 = some c.returnPC) :
    ClosedStep c p 23 t (returned c t) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 23 u
  have stable := here.stable.trans (Stable.peers t writes fun w mem => (safe w mem).1)
  have loaded := here.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 23) := by simpa only [u, applyPeerWrites_regs] using here.pc
  have same : m.regs = (prepare c.base 23 t).regs := preparePeers _ _ _ _
  have linkM := read_prepared (base := c.base) (i := 23) (s := t) same (by decide) link
  have nextM : m.regs.get? .nextPC = some (sequential c.base 23) := read_put u .nextPC _
  have effect : (QEvent.RISCV64.executeScalar (siteAt 23).scalar).run m =
      .ok (.Retire_Success ()) (put m .nextPC c.returnPC) :=
    VarintLength.RISCV64.execute_return m c.returnPC _ linkM nextM e.returnEven
      (e.profile m (stable.put .nextPC _ rfl))
  have ran := (e.ready stable loaded 23 pc).retire effect c.returnPC (read_put m .nextPC c.returnPC)
  simpa only [returned, u, m, prepare, put_peers] using ran

theorem finish {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (here : AtSite c p s t 20) (sp : t.regs.get? .x2 = some c.job)
    (saved : mappedBytes (p.view t) (c.slot 8) 8 = c.returnPC) :
    ∃ u v w q, ClosedStep c p 20 t u ∧ ClosedStep c p 21 u v ∧
      ClosedStep c p 22 v w ∧ ClosedStep c p 23 w q ∧ Stable p s q ∧
      q.regs.get? .PC = some c.returnPC ∧ q.regs.get? .x1 = some c.returnPC ∧
      q.regs.get? .x2 = some c.stack ∧ q.regs.get? .x10 = some (0#64) ∧ q.mem = t.mem := by
  let u := advanceRegister c.base 20 t .x10 (0#64)
  let v := advanceRegister c.base 21 u .x1 c.returnPC
  let w := advanceRegister c.base 22 v .x2 c.stack
  let q := returned c w
  have here21 : AtSite c p s u 21 := here.register .x10 (0#64) rfl rfl
  have here22 : AtSite c p s v 22 := here21.register .x1 c.returnPC rfl rfl
  have here23 : AtSite c p s w 23 := here22.register .x2 c.stack rfl rfl
  have sp21 : u.regs.get? .x2 = some c.job :=
    (unchanged (base := c.base) (i := 20) (s := t) (r := .x10) _ (by decide) (by decide) (by decide)).trans sp
  have sp22 : v.regs.get? .x2 = some c.job :=
    (unchanged (base := c.base) (i := 21) (s := u) (r := .x1) _ (by decide) (by decide) (by decide)).trans sp21
  have link23 : w.regs.get? .x1 = some c.returnPC :=
    (unchanged (base := c.base) (i := 22) (s := v) (r := .x2) _ (by decide) (by decide) (by decide)).trans
      (updated (base := c.base) (i := 21) (s := u) _ (by decide))
  have status23 : w.regs.get? .x10 = some (0#64) :=
    (unchanged (base := c.base) (i := 22) (s := v) (r := .x2) _ (by decide) (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 21) (s := u) (r := .x1) _ (by decide) (by decide) (by decide)).trans
      (updated (base := c.base) (i := 20) (s := t) _ (by decide)))
  have keep (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      q.regs.get? r = w.regs.get? r := by
    unfold q returned
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next, prepare_read next]
  have step20 : ClosedStep c p 20 t u := by
    apply ClosedStep.writeRegister e here.stable here.loaded 20 here.pc .x10 (0#64) (by decide) rfl
    intro m _
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 0 0 rfl rfl
  have step21 : ClosedStep c p 21 u v := by
    apply ClosedStep.load e here21.stable here21.loaded 21 here21.pc .x1 c.returnPC id (by decide)
      (.Regidx 2) (.Regidx 1) 48 rfl c.job (c.slot 8) (stack_index c 8 (by decide))
      (slot_read c 8) (stack_slot c 8 e.stackAligned e.stackLower) saved
    · exact ⟨c.frame, by simp [Call.protected], slotSpan e 8⟩
    · intro m eq
      exact read2 m _ (read_prepared (base := c.base) (i := 21) (s := u) eq (by decide) sp21)
    · intro m
      rfl
    · change Observation.mk _ _ ((u.regs.get? .x2).map fun a => (false,a+48#64,8)) = _
      rw [sp21]
      exact congrArg (fun a => Observation.mk _ _ (some (false,a,8))) (stack_index c 8 (by decide))
  have step22 : ClosedStep c p 22 v w := by
    apply ClosedStep.writeRegister e here22.stable here22.loaded 22 here22.pc .x2 c.stack (by decide) rfl
    intro m eq
    have adjust : c.job + (64#12).signExtend 64 = c.stack := by
      change c.stack - 64#64 + 64#64 = c.stack
      exact BitVec.sub_add_cancel _ _
    have effect := MplexHeader.RISCV64.execute_stack_adjust m c.job 64
      (read_prepared (base := c.base) (i := 22) (s := v) eq (by decide) sp22)
    exact effect.trans (congrArg (fun a => EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put m .x2 a)) adjust)
  have good : Stable p s q := ((here23.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl
  have pc : q.regs.get? .PC = some c.returnPC := read_put (put (prepare c.base 23 w) .nextPC c.returnPC) .PC c.returnPC
  exact ⟨u,v,w,q,step20,step21,step22,returnEdge e here23 link23,good,pc,
    (keep .x1 (by decide) (by decide)).trans link23,
    (keep .x2 (by decide) (by decide)).trans (updated (base := c.base) (i := 22) (s := v) _ (by decide)),
    (keep .x10 (by decide) (by decide)).trans status23,rfl⟩

end Libp2p.MsIs.RISCV64
