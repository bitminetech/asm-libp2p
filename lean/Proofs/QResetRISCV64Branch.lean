import Proofs.QResetRISCV64Invoke

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x10)
open VarintLength.RISCV64 (applyPeerWrites put_peers)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v m')
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem execute_bne (s : Machine) (pc x : Address)
    (disp : BitVec 13) (target : Address)
    (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits (r 10)).run s = .ok x s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp (r 0) (r 10) .BNE).run s =
      .ok (.Retire_Success ()) (if x ≠ 0 then put s .nextPC target else s) := by
  have branch := Discv5.RISCV64.LinuxRAM.permit_jump s target aligned compressed
  have src : (rX_bits (r 10#5)).run s = .ok x s := leftRead
  have zero : (rX_bits (r 0#5)).run s = .ok 0 s := read_x0 s
  by_cases same : x = (0#64) <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, src, zero,
      RETIRE_SUCCESS, same, destination, branch]

def afterBranch (c : Call) (s : Machine) : Machine :=
  let u := prepare c.base 12 s
  if c.request.fits then put u .PC (sitePC c.base 13)
  else put (put u .nextPC (sitePC c.base 18)) .PC (sitePC c.base 18)

theorem branch {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    (a : Active c p s t 12) (value : t.regs.get? .x10 = some (status c.request)) :
    Closed c p [wrapperEvent c 12] t (afterBranch c t) ∧
    Active c p s (afterBranch c t) (if c.request.fits then 13 else 18) ∧
    (afterBranch c t).regs.get? .x10 = some (status c.request) ∧ (afterBranch c t).mem = t.mem := by
  have effects (u : Machine) (st : Stable p s u) (atPC : u.regs.get? .PC = some (sitePC c.base 12))
      (r10 : u.regs.get? .x10 = some (status c.request)) (ready : FetchContext (p.view u) u c.base 12) :
      fetchedStep c.base 12 u (afterBranch c u) := by
    let v := prepare c.base 12 u
    have eff := execute_bne v (sitePC c.base 12) (status c.request) 14 (sitePC c.base 18)
      ((prepare_read (by decide)).trans atPC) (read_x10 _ _ ((prepare_read (by decide)).trans r10))
      (by change (c.base + 30#64) + 14#64 = c.base + 44#64; exact BitVec.add_assoc _ _ _)
      (VarintLength.RISCV64.aligned_offset c.base b.textEven 44 (by decide))
      (b.profile _ (st.put .nextPC _ rfl)).compressed
    by_cases fits : c.request.fits
    · simp only [status, if_pos fits, ne_eq, not_true_eq_false, if_false] at eff
      have next : v.regs.get? .nextPC = some (sitePC c.base 13) := by
        exact (read_put _ _ _).trans (congrArg some (pc_next _ 12 13 rfl))
      simpa only [afterBranch, if_pos fits] using ready.retire eff _ next
    · simp only [status, if_neg fits, show (1 : Address) ≠ 0 by decide, if_true] at eff
      simpa only [afterBranch, if_neg fits] using ready.retire eff _ (read_put _ _ _)
  have commute (writes : List Peer) :
      afterBranch c (applyPeerWrites t writes) = applyPeerWrites (afterBranch c t) writes := by
    by_cases fits : c.request.fits <;> simp only [afterBranch, fits, if_false, if_true, prepare_peers, put_peers]
  have run : Closed c p [wrapperEvent c 12] t (afterBranch c t) := by
    apply Closed.next _ (.done _)
    intro writes safe
    obtain ⟨stable, _, ready⟩ := b.peerReady a.stable a.loaded 12 a.pc writes safe
    have r10 : (applyPeerWrites t writes).regs.get? .x10 = some (status c.request) :=
      (congrArg (·.get? .x10) (VarintLength.RISCV64.applyPeerWrites_regs _ _)).trans value
    exact Step.wrapper 12 (commute writes ▸ effects _ stable ready.pc r10 ready)
  refine ⟨run, ?_⟩
  by_cases fits : c.request.fits
  · simp only [afterBranch, if_pos fits]
    refine ⟨⟨(a.stable.put .nextPC _ rfl).put .PC _ rfl, a.loaded.memory rfl, read_put _ _ _,
      ?_⟩, ?_, rfl⟩
    · exact (read_put_other _ _ _ _ (by decide)).trans ((prepare_read (by decide)).trans a.stack)
    · exact (read_put_other _ _ _ _ (by decide)).trans ((prepare_read (by decide)).trans value)
  · simp only [afterBranch, if_neg fits]
    refine ⟨⟨((a.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl,
      a.loaded.memory rfl, read_put _ _ _, ?_⟩, ?_, rfl⟩
    · exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans
        ((prepare_read (by decide)).trans a.stack))
    · exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans
        ((prepare_read (by decide)).trans value))

end Libp2p.QReset.RISCV64
