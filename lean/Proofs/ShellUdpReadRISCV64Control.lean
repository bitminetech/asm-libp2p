import Proofs.ShellUdpReadRISCV64Return
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem branch22 (b : Boundary p s base state stop) (l : Live p s base t 22)
    {x y : Address} (rc : t.regs.get? .x5 = some x)
    (rhs : t.regs.get? .x28 = some y) :
    Prefix p base stop state t [event base 22]
      (if x.toNat < y.toNat then jumpAdvanced base 22 t (sitePC base 56) else fallthrough base 22 t) := by
  have target : sitePC base 22 + sign_extend (m := 64) (136#13) = sitePC base 56 := by
    change base + 88#64 + 136#64 = base + 224#64
    rw [BitVec.add_assoc]
    rfl
  have h := below_prefix b l.stable l.image 22 l.pc (.Regidx 5) (.Regidx 28)
    x y 136 rfl
    (fun u regs => reg5 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg28 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 224 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch38 (b : Boundary p s base state stop) (l : Live p s base t 38)
    {x y : Address} (rc : t.regs.get? .x5 = some x)
    (rhs : t.regs.get? .x10 = some y) :
    Prefix p base stop state t [event base 38]
      (if x.toNat < y.toNat then jumpAdvanced base 38 t (sitePC base 56) else fallthrough base 38 t) := by
  have target : sitePC base 38 + sign_extend (m := 64) (72#13) = sitePC base 56 := by
    change base + 152#64 + 72#64 = base + 224#64
    rw [BitVec.add_assoc]
    rfl
  have h := below_prefix b l.stable l.image 38 l.pc (.Regidx 5) (.Regidx 10)
    x y 72 rfl
    (fun u regs => reg5 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg10 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 224 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch44 (b : Boundary p s base state stop) (l : Live p s base t 44)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 44]
      (if x ≠ 0#64 then jumpAdvanced base 44 t (sitePC base 56) else fallthrough base 44 t) := by
  have target : sitePC base 44 + sign_extend (m := 64) (48#13) = sitePC base 56 := by
    change base + 176#64 + 48#64 = base + 224#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 44 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 48 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 224 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem stackAlign (b : Boundary p s base state stop) : state.frame.toNat % 8 = 0 := by
  have lo := b.reserve
  have ok := b.stackAligned
  rw [Args.frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact lo)]
  change (state.sp.toNat - 208) % 8 = 0
  omega

theorem addAlign {p : Address} (h : p.toNat % 8 = 0) (j : Nat) (align : j % 8 = 0) :
    (p+word j).toNat % 8 = 0 := by
  simp [word,BitVec.toNat_add]
  omega

theorem scratch (b : Boundary p s base state stop)
    (j : Nat) (fit : j+8 ≤ 208) (align : j % 8 = 0) : Slot state (state.frame+word j) :=
  ⟨addAlign (stackAlign b) j align,.inl ⟨j,fit,rfl⟩⟩

theorem dataSlot (b : Boundary p s base state stop)
    (j : Nat) (fit : j+8 ≤ state.extent) (align : j % 8 = 0) : Slot state (state.ctx+word j) :=
  ⟨addAlign b.stateAligned j align,.inr (.inl ⟨j,fit,rfl⟩)⟩

theorem execute_unlinked_jump (s : Machine) (pc next : BitVec 64) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) imm)) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have jump := permit_jump s _ aligned compressed
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, jump]
  rfl


theorem branch55 (b : Boundary p s base state stop) (l : Live p s base t 55) :
    Prefix p base stop state t [event base 55] (jumpAdvanced base 55 t (sitePC base 15)) := by
  rw [← observe_quiet _ _ _ (by decide)]
  apply instruction_prefix b l.stable l.image 55 l.pc ?_ (read_put _ _ _)
  intro writes allowed
  let u := prepared base 55 (applyPeerWrites t writes)
  have stable : Stable p s u :=
    ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
  have atPC : u.regs.get? .PC = some (sitePC base 55) := by
    rw [show u.regs = _ from prepared_regs_peers base 55 t writes,prepared,
      read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
    exact l.pc
  have nextPC : u.regs.get? .nextPC = some (sequentialTarget base 55) := by
    rw [show u.regs = _ from prepared_regs_peers base 55 t writes,prepared,read_put]
  have target : sitePC base 55 + sign_extend (m := 64) (2096992#21) = sitePC base 15 := by
    change base + 220#64 + 18446744073709551456#64 = base + 60#64
    rw [BitVec.add_assoc];rfl
  have aligned : Sail.BitVec.access (sitePC base 55 + sign_extend (m := 64) (2096992#21)) 0 = 0#1 := by
    rw [target]
    exact evenOffset base 60 b.even (by decide)
  have h := execute_unlinked_jump u _ _ 2096992#21 atPC nextPC aligned (b.profile _ stable).1
  rw [target] at h
  simpa only [u,prepared,put_peers] using h
theorem execute_call (s : Machine) (pc link : BitVec 64) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (nextPC : s.regs.get? .nextPC = some link)
    (aligned : Sail.BitVec.access (pc + offset.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (.Regidx 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + offset.signExtend 64)) .x1 link) := by
  have next : (get_next_pc ()).run s = .ok link s := run_read s .nextPC link nextPC
  have current : (LeanRV64D.readReg .PC).run s = .ok pc s := run_read s .PC pc atPC
  have jump : (jump_to (pc + sign_extend (m := 64) offset)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + offset.signExtend 64)) :=
    permit_jump s (pc + offset.signExtend 64) aligned compressed
  simp only [execute_JAL, run_bind, next, current, jump, run_pure]
  rfl


def invoked43 (base : Address) (t : Machine) :=
  put (put (put (prepared base 43 t) .nextPC (addressBase base)) .x1 (base+176#64)) .PC (addressBase base)

theorem callStep43 (b : Boundary p s base state stop) (l : Live p s base t 43) :
    Prefix p base stop state t [event base 43] (invoked43 base t) := by
  rw [← observe_quiet _ _ _ (by decide)]
  unfold invoked43
  apply instruction_prefix b l.stable l.image 43 l.pc
  · intro writes allowed
    let u := prepared base 43 (applyPeerWrites t writes)
    have stable : Stable p s u :=
      ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
    have atPC : u.regs.get? .PC = some (sitePC base 43) := by
      rw [show u.regs = _ from prepared_regs_peers base 43 t writes,prepared,
        read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact l.pc
    have nextPC : u.regs.get? .nextPC = some (base+176#64) := by
      rw [show u.regs = _ from prepared_regs_peers base 43 t writes,prepared,read_put]
      change some (base + 172#64 + 4#64) = some (base + 176#64)
      rw [BitVec.add_assoc];rfl
    have target : sitePC base 43 + (2094964#21).signExtend 64 = addressBase base := by
      change base + 172#64 + 18446744073709549428#64 = base - 2016#64
      rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    have aligned : Sail.BitVec.access (sitePC base 43 + (2094964#21).signExtend 64) 0 = 0#1 := by
      rw [target,addressBase,BitVec.sub_eq_add_neg]
      exact evenOffset base 18446744073709549600 b.even (by decide)
    have h := execute_call u (sitePC base 43) (base+176#64) 2094964#21 atPC nextPC aligned (b.profile _ stable).1
    rw [target] at h
    simpa only [u,prepared,put_peers] using h
  · rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x1),read_put]

end Libp2p.ShellUdpRead.RISCV64
