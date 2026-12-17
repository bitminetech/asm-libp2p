import Proofs.ShellCloseRISCV64Return
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem branch11 (b : Boundary p s base state stop) (l : Live p s base t 11)
    {x : Address} (rc : t.regs.get? .x14 = some x)
     :
    Prefix p base stop state t [event base 11]
      (if x ≠ 0#64 then jumpAdvanced base 11 t (sitePC base 17) else fallthrough base 11 t) := by
  have target : sitePC base 11 + sign_extend (m := 64) (24#13) = sitePC base 17 := by
    change base + 44#64 + 24#64 = base + 68#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 11 l.pc (.Regidx 14) (.Regidx 0)
    x 0#64 24 rfl
    (fun u regs => reg14 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 68 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch14 (b : Boundary p s base state stop) (l : Live p s base t 14)
    {x : Address} (rc : t.regs.get? .x15 = some x)
     :
    Prefix p base stop state t [event base 14]
      (if x ≠ 0#64 then jumpAdvanced base 14 t (sitePC base 19) else fallthrough base 14 t) := by
  have target : sitePC base 14 + sign_extend (m := 64) (20#13) = sitePC base 19 := by
    change base + 56#64 + 20#64 = base + 76#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 14 l.pc (.Regidx 15) (.Regidx 0)
    x 0#64 20 rfl
    (fun u regs => reg15 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 76 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch20 (b : Boundary p s base state stop) (l : Live p s base t 20)
    {x : Address} (rc : t.regs.get? .x15 = some x)
     :
    Prefix p base stop state t [event base 20]
      (if x = 0#64 then jumpAdvanced base 20 t (sitePC base 29) else fallthrough base 20 t) := by
  have target : sitePC base 20 + sign_extend (m := 64) (36#13) = sitePC base 29 := by
    change base + 80#64 + 36#64 = base + 116#64
    rw [BitVec.add_assoc]
    rfl
  have h := beq_prefix b l.stable l.image 20 l.pc (.Regidx 15) (.Regidx 0)
    x 0#64 36 rfl
    (fun u regs => reg15 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 116 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch30 (b : Boundary p s base state stop) (l : Live p s base t 30)
    {x : Address} (rc : t.regs.get? .x17 = some x)
     :
    Prefix p base stop state t [event base 30]
      (if x ≠ 0#64 then jumpAdvanced base 30 t (sitePC base 8) else fallthrough base 30 t) := by
  have target : sitePC base 30 + sign_extend (m := 64) (8104#13) = sitePC base 8 := by
    change base + 120#64 + 18446744073709551528#64 = base + 32#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 30 l.pc (.Regidx 17) (.Regidx 0)
    x 0#64 8104 rfl
    (fun u regs => reg17 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 32 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch32 (b : Boundary p s base state stop) (l : Live p s base t 32)
    {x : Address} (rc : t.regs.get? .x14 = some x)
     :
    Prefix p base stop state t [event base 32]
      (if x ≠ 0#64 then jumpAdvanced base 32 t (sitePC base 38) else fallthrough base 32 t) := by
  have target : sitePC base 32 + sign_extend (m := 64) (24#13) = sitePC base 38 := by
    change base + 128#64 + 24#64 = base + 152#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 32 l.pc (.Regidx 14) (.Regidx 0)
    x 0#64 24 rfl
    (fun u regs => reg14 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 152 b.even (by decide))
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


theorem branch16 (b : Boundary p s base state stop) (l : Live p s base t 16) :
    Prefix p base stop state t [event base 16] (jumpAdvanced base 16 t (sitePC base 19)) := by
  rw [← observe_quiet _ _ _ (by decide)]
  apply instruction_prefix b l.stable l.image 16 l.pc ?_ (read_put _ _ _)
  intro writes allowed
  let u := prepared base 16 (applyPeerWrites t writes)
  have stable : Stable p s u :=
    ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
  have atPC : u.regs.get? .PC = some (sitePC base 16) := by
    rw [show u.regs = _ from prepared_regs_peers base 16 t writes,prepared,
      read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
    exact l.pc
  have nextPC : u.regs.get? .nextPC = some (sequentialTarget base 16) := by
    rw [show u.regs = _ from prepared_regs_peers base 16 t writes,prepared,read_put]
  have target : sitePC base 16 + sign_extend (m := 64) (12#21) = sitePC base 19 := by
    change base + 64#64 + 12#64 = base + 76#64
    rw [BitVec.add_assoc];rfl
  have aligned : Sail.BitVec.access (sitePC base 16 + sign_extend (m := 64) (12#21)) 0 = 0#1 := by
    rw [target]
    exact evenOffset base 76 b.even (by decide)
  have h := execute_unlinked_jump u _ _ 12#21 atPC nextPC aligned (b.profile _ stable).1
  rw [target] at h
  simpa only [u,prepared,put_peers] using h

theorem branch37 (b : Boundary p s base state stop) (l : Live p s base t 37) :
    Prefix p base stop state t [event base 37] (jumpAdvanced base 37 t (sitePC base 8)) := by
  rw [← observe_quiet _ _ _ (by decide)]
  apply instruction_prefix b l.stable l.image 37 l.pc ?_ (read_put _ _ _)
  intro writes allowed
  let u := prepared base 37 (applyPeerWrites t writes)
  have stable : Stable p s u :=
    ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
  have atPC : u.regs.get? .PC = some (sitePC base 37) := by
    rw [show u.regs = _ from prepared_regs_peers base 37 t writes,prepared,
      read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
    exact l.pc
  have nextPC : u.regs.get? .nextPC = some (sequentialTarget base 37) := by
    rw [show u.regs = _ from prepared_regs_peers base 37 t writes,prepared,read_put]
  have target : sitePC base 37 + sign_extend (m := 64) (2097036#21) = sitePC base 8 := by
    change base + 148#64 + 18446744073709551500#64 = base + 32#64
    rw [BitVec.add_assoc];rfl
  have aligned : Sail.BitVec.access (sitePC base 37 + sign_extend (m := 64) (2097036#21)) 0 = 0#1 := by
    rw [target]
    exact evenOffset base 32 b.even (by decide)
  have h := execute_unlinked_jump u _ _ 2097036#21 atPC nextPC aligned (b.profile _ stable).1
  rw [target] at h
  simpa only [u,prepared,put_peers] using h

end Libp2p.ShellClose.RISCV64
