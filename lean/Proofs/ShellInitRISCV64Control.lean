import Proofs.ShellInitRISCV64Return
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem branch5 (b : Boundary p s base state stop) (l : Live p s base t 5)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 5]
      (if x ≠ 0#64 then jumpAdvanced base 5 t (sitePC base 39) else fallthrough base 5 t) := by
  have target : sitePC base 5 + sign_extend (m := 64) (136#13) = sitePC base 39 := by
    change base + 20#64 + 136#64 = base + 156#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 5 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 136 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 156 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch10 (b : Boundary p s base state stop) (l : Live p s base t 10)
    {x y : Address} (rc : t.regs.get? .x12 = some x)
    (rhs : t.regs.get? .x13 = some y) :
    Prefix p base stop state t [event base 10]
      (if x.toNat < y.toNat then jumpAdvanced base 10 t (sitePC base 39) else fallthrough base 10 t) := by
  have target : sitePC base 10 + sign_extend (m := 64) (116#13) = sitePC base 39 := by
    change base + 40#64 + 116#64 = base + 156#64
    rw [BitVec.add_assoc]
    rfl
  have h := below_prefix b l.stable l.image 10 l.pc (.Regidx 12) (.Regidx 13)
    x y 116 rfl
    (fun u regs => reg12 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg13 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 156 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch17 (b : Boundary p s base state stop) (l : Live p s base t 17)
    {x : Address} (rc : t.regs.get? .x17 = some x)
     :
    Prefix p base stop state t [event base 17]
      (if x ≠ 0#64 then jumpAdvanced base 17 t (sitePC base 14) else fallthrough base 17 t) := by
  have target : sitePC base 17 + sign_extend (m := 64) (8180#13) = sitePC base 14 := by
    change base + 68#64 + 18446744073709551604#64 = base + 56#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 17 l.pc (.Regidx 17) (.Regidx 0)
    x 0#64 8180 rfl
    (fun u regs => reg17 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 56 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch36 (b : Boundary p s base state stop) (l : Live p s base t 36)
    {x : Address} (rc : t.regs.get? .x17 = some x)
     :
    Prefix p base stop state t [event base 36]
      (if x ≠ 0#64 then jumpAdvanced base 36 t (sitePC base 31) else fallthrough base 36 t) := by
  have target : sitePC base 36 + sign_extend (m := 64) (8172#13) = sitePC base 31 := by
    change base + 144#64 + 18446744073709551596#64 = base + 124#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 36 l.pc (.Regidx 17) (.Regidx 0)
    x 0#64 8172 rfl
    (fun u regs => reg17 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 124 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem stackAlign (b : Boundary p s base state stop) : state.frame.toNat % 8 = 0 := by
  have lo := b.reserve
  have ok := b.stackAligned
  rw [Args.frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact lo)]
  change (state.sp.toNat - 64) % 8 = 0
  omega

theorem addAlign {p : Address} (h : p.toNat % 8 = 0) (j : Nat) (align : j % 8 = 0) :
    (p+word j).toNat % 8 = 0 := by
  simp [word,BitVec.toNat_add]
  omega

theorem scratch (b : Boundary p s base state stop)
    (j : Nat) (fit : j+8 ≤ 64) (align : j % 8 = 0) : Slot state (state.frame+word j) :=
  ⟨addAlign (stackAlign b) j align,.inl ⟨j,fit,rfl⟩⟩

theorem dataSlot (b : Boundary p s base state stop)
    (j : Nat) (fit : j+8 ≤ state.size.toNat) (align : j % 8 = 0) : Slot state (state.ctx+word j) :=
  ⟨addAlign b.stateAligned j align,.inr ⟨j,fit,rfl⟩⟩

def invoked (base : Address) (t : Machine) :=
  put (put (put (prepared base 4 t) .nextPC (layoutBase base)) .x1 (resume base)) .PC (layoutBase base)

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


theorem callStep (b : Boundary p s base state stop) (l : Live p s base t 4) :
    Prefix p base stop state t [event base 4] (invoked base t) := by
  rw [← observe_quiet _ _ _ (by decide)]
  unfold invoked
  apply instruction_prefix b l.stable l.image 4 l.pc
  · intro writes allowed
    let u := prepared base 4 (applyPeerWrites t writes)
    have stable : Stable p s u :=
      ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
    have atPC : u.regs.get? .PC = some (sitePC base 4) := by
      rw [show u.regs = _ from prepared_regs_peers base 4 t writes,prepared,
        read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact l.pc
    have nextPC : u.regs.get? .nextPC = some (resume base) := by
      rw [show u.regs = _ from prepared_regs_peers base 4 t writes,prepared,read_put]
      change some (base + 16#64 + 4#64) = some (base + 20#64)
      rw [BitVec.add_assoc];rfl
    have target : sitePC base 4 + (2096976#21).signExtend 64 = layoutBase base := by
      change base + 16#64 + 18446744073709551440#64 = base - 160#64
      rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    have aligned : Sail.BitVec.access (sitePC base 4 + (2096976#21).signExtend 64) 0 = 0#1 := by
      rw [target,layoutBase,BitVec.sub_eq_add_neg]
      exact evenOffset base 18446744073709551456 b.even (by decide)
    have h := execute_call u (sitePC base 4) (resume base) 2096976#21 atPC nextPC aligned (b.profile _ stable).1
    rw [target] at h
    simpa only [u,prepared,put_peers] using h
  · rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x1),read_put]

end Libp2p.ShellInit.RISCV64
