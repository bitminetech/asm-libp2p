import Proofs.ShellFlushRISCV64Return
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem branch10 (b : Boundary p s base state stop) (l : Live p s base t 10)
    {x : Address} (rc : t.regs.get? .x20 = some x)
     :
    Prefix p base stop state t [event base 10]
      (if x = 0#64 then jumpAdvanced base 10 t (sitePC base 70) else fallthrough base 10 t) := by
  have target : sitePC base 10 + sign_extend (m := 64) (240#13) = sitePC base 70 := by
    change base + 40#64 + 240#64 = base + 280#64
    rw [BitVec.add_assoc]
    rfl
  have h := beq_prefix b l.stable l.image 10 l.pc (.Regidx 20) (.Regidx 0)
    x 0#64 240 rfl
    (fun u regs => reg20 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 280 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch18 (b : Boundary p s base state stop) (l : Live p s base t 18)
    {x y : Address} (rc : t.regs.get? .x5 = some x)
    (rhs : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 18]
      (if x.toNat < y.toNat then jumpAdvanced base 18 t (sitePC base 71) else fallthrough base 18 t) := by
  have target : sitePC base 18 + sign_extend (m := 64) (212#13) = sitePC base 71 := by
    change base + 72#64 + 212#64 = base + 284#64
    rw [BitVec.add_assoc]
    rfl
  have h := below_prefix b l.stable l.image 18 l.pc (.Regidx 5) (.Regidx 6)
    x y 212 rfl
    (fun u regs => reg5 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg6 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 284 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch32 (b : Boundary p s base state stop) (l : Live p s base t 32)
    {x y : Address} (rc : t.regs.get? .x10 = some x)
    (rhs : t.regs.get? .x31 = some y) :
    Prefix p base stop state t [event base 32]
      (if x = y then jumpAdvanced base 32 t (sitePC base 37) else fallthrough base 32 t) := by
  have target : sitePC base 32 + sign_extend (m := 64) (20#13) = sitePC base 37 := by
    change base + 128#64 + 20#64 = base + 148#64
    rw [BitVec.add_assoc]
    rfl
  have h := beq_prefix b l.stable l.image 32 l.pc (.Regidx 10) (.Regidx 31)
    x y 20 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg31 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 148 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch33 (b : Boundary p s base state stop) (l : Live p s base t 33)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 33]
      (if x = 0#64 then jumpAdvanced base 33 t (sitePC base 37) else fallthrough base 33 t) := by
  have target : sitePC base 33 + sign_extend (m := 64) (16#13) = sitePC base 37 := by
    change base + 132#64 + 16#64 = base + 148#64
    rw [BitVec.add_assoc]
    rfl
  have h := beq_prefix b l.stable l.image 33 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 16 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 148 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch34 (b : Boundary p s base state stop) (l : Live p s base t 34)
    {x y : Address} (rc : t.regs.get? .x20 = some x)
    (rhs : t.regs.get? .x10 = some y) :
    Prefix p base stop state t [event base 34]
      (if x.toNat < y.toNat then jumpAdvanced base 34 t (sitePC base 62) else fallthrough base 34 t) := by
  have target : sitePC base 34 + sign_extend (m := 64) (112#13) = sitePC base 62 := by
    change base + 136#64 + 112#64 = base + 248#64
    rw [BitVec.add_assoc]
    rfl
  have h := below_prefix b l.stable l.image 34 l.pc (.Regidx 20) (.Regidx 10)
    x y 112 rfl
    (fun u regs => reg20 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg10 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 248 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch36 (b : Boundary p s base state stop) (l : Live p s base t 36)
    {x y : Address} (rc : t.regs.get? .x19 = some x)
    (rhs : t.regs.get? .x20 = some y) :
    Prefix p base stop state t [event base 36]
      (if x ≠ y then jumpAdvanced base 36 t (sitePC base 21) else fallthrough base 36 t) := by
  have target : sitePC base 36 + sign_extend (m := 64) (8132#13) = sitePC base 21 := by
    change base + 144#64 + 18446744073709551556#64 = base + 84#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 36 l.pc (.Regidx 19) (.Regidx 20)
    x y 8132 rfl
    (fun u regs => reg19 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg20 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 84 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch37 (b : Boundary p s base state stop) (l : Live p s base t 37)
    {x : Address} (rc : t.regs.get? .x19 = some x)
     :
    Prefix p base stop state t [event base 37]
      (if x = 0#64 then jumpAdvanced base 37 t (sitePC base 70) else fallthrough base 37 t) := by
  have target : sitePC base 37 + sign_extend (m := 64) (132#13) = sitePC base 70 := by
    change base + 148#64 + 132#64 = base + 280#64
    rw [BitVec.add_assoc]
    rfl
  have h := beq_prefix b l.stable l.image 37 l.pc (.Regidx 19) (.Regidx 0)
    x 0#64 132 rfl
    (fun u regs => reg19 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 280 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch60 (b : Boundary p s base state stop) (l : Live p s base t 60)
    {x : Address} (rc : t.regs.get? .x21 = some x)
     :
    Prefix p base stop state t [event base 60]
      (if x = 0#64 then jumpAdvanced base 60 t (sitePC base 70) else fallthrough base 60 t) := by
  have target : sitePC base 60 + sign_extend (m := 64) (40#13) = sitePC base 70 := by
    change base + 240#64 + 40#64 = base + 280#64
    rw [BitVec.add_assoc]
    rfl
  have h := beq_prefix b l.stable l.image 60 l.pc (.Regidx 21) (.Regidx 0)
    x 0#64 40 rfl
    (fun u regs => reg21 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 280 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch63 (b : Boundary p s base state stop) (l : Live p s base t 63)
    {x : Address} (rc : t.regs.get? .x19 = some x)
     :
    Prefix p base stop state t [event base 63]
      (if x ≠ 0#64 then jumpAdvanced base 63 t (sitePC base 51) else fallthrough base 63 t) := by
  have target : sitePC base 63 + sign_extend (m := 64) (8144#13) = sitePC base 51 := by
    change base + 252#64 + 18446744073709551568#64 = base + 204#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 63 l.pc (.Regidx 19) (.Regidx 0)
    x 0#64 8144 rfl
    (fun u regs => reg19 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 204 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem stackAlign (b : Boundary p s base state stop) : state.frame.toNat % 8 = 0 := by
  have lo := b.reserve
  have ok := b.stackAligned
  rw [Args.frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact lo)]
  change (state.sp.toNat - 160) % 8 = 0
  omega

theorem addAlign {p : Address} (h : p.toNat % 8 = 0) (j : Nat) (align : j % 8 = 0) :
    (p+word j).toNat % 8 = 0 := by
  simp [word,BitVec.toNat_add]
  omega

theorem scratch (b : Boundary p s base state stop)
    (j : Nat) (fit : j+8 ≤ 160) (align : j % 8 = 0) : Slot state (state.frame+word j) :=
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


theorem branch61 (b : Boundary p s base state stop) (l : Live p s base t 61) :
    Prefix p base stop state t [event base 61] (jumpAdvanced base 61 t (sitePC base 64)) := by
  rw [← observe_quiet _ _ _ (by decide)]
  apply instruction_prefix b l.stable l.image 61 l.pc ?_ (read_put _ _ _)
  intro writes allowed
  let u := prepared base 61 (applyPeerWrites t writes)
  have stable : Stable p s u :=
    ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
  have atPC : u.regs.get? .PC = some (sitePC base 61) := by
    rw [show u.regs = _ from prepared_regs_peers base 61 t writes,prepared,
      read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
    exact l.pc
  have nextPC : u.regs.get? .nextPC = some (sequentialTarget base 61) := by
    rw [show u.regs = _ from prepared_regs_peers base 61 t writes,prepared,read_put]
  have target : sitePC base 61 + sign_extend (m := 64) (12#21) = sitePC base 64 := by
    change base + 244#64 + 12#64 = base + 256#64
    rw [BitVec.add_assoc];rfl
  have aligned : Sail.BitVec.access (sitePC base 61 + sign_extend (m := 64) (12#21)) 0 = 0#1 := by
    rw [target]
    exact evenOffset base 256 b.even (by decide)
  have h := execute_unlinked_jump u _ _ 12#21 atPC nextPC aligned (b.profile _ stable).1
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


def invoked49 (base : Address) (t : Machine) :=
  put (put (put (prepared base 49 t) .nextPC (moveBase base)) .x1 (base+200#64)) .PC (moveBase base)

theorem callStep49 (b : Boundary p s base state stop) (l : Live p s base t 49) :
    Prefix p base stop state t [event base 49] (invoked49 base t) := by
  rw [← observe_quiet _ _ _ (by decide)]
  unfold invoked49
  apply instruction_prefix b l.stable l.image 49 l.pc
  · intro writes allowed
    let u := prepared base 49 (applyPeerWrites t writes)
    have stable : Stable p s u :=
      ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
    have atPC : u.regs.get? .PC = some (sitePC base 49) := by
      rw [show u.regs = _ from prepared_regs_peers base 49 t writes,prepared,
        read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact l.pc
    have nextPC : u.regs.get? .nextPC = some (base+200#64) := by
      rw [show u.regs = _ from prepared_regs_peers base 49 t writes,prepared,read_put]
      change some (base + 196#64 + 4#64) = some (base + 200#64)
      rw [BitVec.add_assoc];rfl
    have target : sitePC base 49 + (124#21).signExtend 64 = moveBase base := by
      change base + 196#64 + 124#64 = base + 320#64
      rw [BitVec.add_assoc];rfl
    have aligned : Sail.BitVec.access (sitePC base 49 + (124#21).signExtend 64) 0 = 0#1 := by
      rw [target,moveBase]
      exact evenOffset base 320 b.even (by decide)
    have h := execute_call u (sitePC base 49) (base+200#64) 124#21 atPC nextPC aligned (b.profile _ stable).1
    rw [target] at h
    simpa only [u,prepared,put_peers] using h
  · rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x1),read_put]

def invoked59 (base : Address) (t : Machine) :=
  put (put (put (prepared base 59 t) .nextPC (eventBase base)) .x1 (base+240#64)) .PC (eventBase base)

theorem callStep59 (b : Boundary p s base state stop) (l : Live p s base t 59) :
    Prefix p base stop state t [event base 59] (invoked59 base t) := by
  rw [← observe_quiet _ _ _ (by decide)]
  unfold invoked59
  apply instruction_prefix b l.stable l.image 59 l.pc
  · intro writes allowed
    let u := prepared base 59 (applyPeerWrites t writes)
    have stable : Stable p s u :=
      ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
    have atPC : u.regs.get? .PC = some (sitePC base 59) := by
      rw [show u.regs = _ from prepared_regs_peers base 59 t writes,prepared,
        read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact l.pc
    have nextPC : u.regs.get? .nextPC = some (base+240#64) := by
      rw [show u.regs = _ from prepared_regs_peers base 59 t writes,prepared,read_put]
      change some (base + 236#64 + 4#64) = some (base + 240#64)
      rw [BitVec.add_assoc];rfl
    have target : sitePC base 59 + (2096724#21).signExtend 64 = eventBase base := by
      change base + 236#64 + 18446744073709551188#64 = base - 192#64
      rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    have aligned : Sail.BitVec.access (sitePC base 59 + (2096724#21).signExtend 64) 0 = 0#1 := by
      rw [target,eventBase,BitVec.sub_eq_add_neg]
      exact evenOffset base 18446744073709551424 b.even (by decide)
    have h := execute_call u (sitePC base 59) (base+240#64) 2096724#21 atPC nextPC aligned (b.profile _ stable).1
    rw [target] at h
    simpa only [u,prepared,put_peers] using h
  · rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x1),read_put]

def invoked69 (base : Address) (t : Machine) :=
  put (put (put (prepared base 69 t) .nextPC (dropBase base)) .x1 (base+280#64)) .PC (dropBase base)

theorem callStep69 (b : Boundary p s base state stop) (l : Live p s base t 69) :
    Prefix p base stop state t [event base 69] (invoked69 base t) := by
  rw [← observe_quiet _ _ _ (by decide)]
  unfold invoked69
  apply instruction_prefix b l.stable l.image 69 l.pc
  · intro writes allowed
    let u := prepared base 69 (applyPeerWrites t writes)
    have stable : Stable p s u :=
      ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
    have atPC : u.regs.get? .PC = some (sitePC base 69) := by
      rw [show u.regs = _ from prepared_regs_peers base 69 t writes,prepared,
        read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact l.pc
    have nextPC : u.regs.get? .nextPC = some (base+280#64) := by
      rw [show u.regs = _ from prepared_regs_peers base 69 t writes,prepared,read_put]
      change some (base + 276#64 + 4#64) = some (base + 280#64)
      rw [BitVec.add_assoc];rfl
    have target : sitePC base 69 + (2096748#21).signExtend 64 = dropBase base := by
      change base + 276#64 + 18446744073709551212#64 = base - 128#64
      rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    have aligned : Sail.BitVec.access (sitePC base 69 + (2096748#21).signExtend 64) 0 = 0#1 := by
      rw [target,dropBase,BitVec.sub_eq_add_neg]
      exact evenOffset base 18446744073709551488 b.even (by decide)
    have h := execute_call u (sitePC base 69) (base+280#64) 2096748#21 atPC nextPC aligned (b.profile _ stable).1
    rw [target] at h
    simpa only [u,prepared,put_peers] using h
  · rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x1),read_put]

end Libp2p.ShellFlush.RISCV64
