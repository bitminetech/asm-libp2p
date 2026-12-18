import Proofs.ShellEntryRISCV64Steps
import Proofs.ShellBindRISCV64Return
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}
theorem above_prefix {placement : Placement} {s t : Machine} {base stop target : Address} {state : Args}

    (boundary : Boundary placement s base state stop)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 111) (pc : t.regs.get? .PC = some (sitePC base i))
    (left right : regidx) (x y : Address) (immediate : BitVec 13)
    (encoded : (siteAt i).scalar = .BTYPE (immediate, right, left, .BGEU))
    (readLeft : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits left).run u = .ok x u)
    (readRight : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits right).run u = .ok y u)
    (targetPC : sitePC base i + sign_extend (m := 64) immediate = target)
    (targetEven : Sail.BitVec.access target 0 = 0#1) :
    Prefix placement base stop state t [siteObservation base i t]
      (if y.toNat ≤ x.toNat then jumpAdvanced base i t target else fallthrough base i t) := by
  have execute (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe placement base state stop w.1) :
      let u := prepared base i (applyPeerWrites t writes)
      (executeScalar (siteAt i).scalar).run u =
        .ok (.Retire_Success ()) (if y.toNat ≤ x.toNat then put u .nextPC target else u) := by
    let u := prepared base i (applyPeerWrites t writes)
    have preserved := prepared_regs_peers base i t writes
    have ready : Stable placement s u :=
      ((local_context stable image writes safe).1).put .nextPC _ rfl
    have here : u.regs.get? .PC = some (sitePC base i) := by
      rw [show u.regs = _ from preserved, prepared, read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact pc
    rw [encoded]
    exact ShellEntry.RISCV64.execute_bgeu u (sitePC base i) x y left right immediate target
      here (readLeft u preserved) (readRight u preserved) targetPC targetEven (boundary.profile _ ready).1
  by_cases taken : y.toNat ≤ x.toNat
  · rw [if_pos taken]
    apply instruction_prefix boundary stable image i pc ?_ (read_put _ _ _)
    intro writes allowed
    have run := execute writes allowed
    dsimp only at run
    rw [if_pos taken] at run
    simpa only [prepared, put_peers] using run
  · rw [if_neg taken]
    apply instruction_prefix boundary stable image i pc ?_ (read_put _ _ _)
    intro writes allowed
    have run := execute writes allowed
    dsimp only at run
    rw [if_neg taken] at run
    simpa only [prepared, put_peers] using run



theorem branch20 (b : Boundary p s base state stop) (l : Live p s base t 20)
    {x y : Address} (rc : t.regs.get? .x5 = some x)
    (rhs : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 20]
      (if y.toNat ≤ x.toNat then jumpAdvanced base 20 t (sitePC base 100) else fallthrough base 20 t) := by
  have target : sitePC base 20 + sign_extend (m := 64) (270#13) = sitePC base 100 := by
    change base + 56#64 + 270#64 = base + 326#64
    rw [BitVec.add_assoc]
    rfl
  have h := above_prefix b l.stable l.image 20 l.pc (.Regidx 5) (.Regidx 6)
    x y 270 rfl
    (fun u regs => reg5 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg6 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 326 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch24 (b : Boundary p s base state stop) (l : Live p s base t 24)
    {x y : Address} (rc : t.regs.get? .x5 = some x)
    (rhs : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 24]
      (if x ≠ y then jumpAdvanced base 24 t (sitePC base 26) else fallthrough base 24 t) := by
  have target : sitePC base 24 + sign_extend (m := 64) (6#13) = sitePC base 26 := by
    change base + 68#64 + 6#64 = base + 74#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 24 l.pc (.Regidx 5) (.Regidx 6)
    x y 6 rfl
    (fun u regs => reg5 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg6 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 74 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch32 (b : Boundary p s base state stop) (l : Live p s base t 32)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 32]
      (if x.toInt < (0#64).toInt then jumpAdvanced base 32 t (sitePC base 94) else fallthrough base 32 t) := by
  have target : sitePC base 32 + sign_extend (m := 64) (208#13) = sitePC base 94 := by
    change base + 94#64 + 208#64 = base + 302#64
    rw [BitVec.add_assoc]
    rfl
  have h := signed_prefix b l.stable l.image 32 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 208 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 302 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch35 (b : Boundary p s base state stop) (l : Live p s base t 35)
    {x y : Address} (rc : t.regs.get? .x20 = some x)
    (rhs : t.regs.get? .x5 = some y) :
    Prefix p base stop state t [event base 35]
      (if x ≠ y then jumpAdvanced base 35 t (sitePC base 45) else fallthrough base 35 t) := by
  have target : sitePC base 35 + sign_extend (m := 64) (28#13) = sitePC base 45 := by
    change base + 102#64 + 28#64 = base + 130#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 35 l.pc (.Regidx 20) (.Regidx 5)
    x y 28 rfl
    (fun u regs => reg20 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg5 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 130 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch72 (b : Boundary p s base state stop) (l : Live p s base t 72)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 72]
      (if x.toInt < (0#64).toInt then jumpAdvanced base 72 t (sitePC base 96) else fallthrough base 72 t) := by
  have target : sitePC base 72 + sign_extend (m := 64) (96#13) = sitePC base 96 := by
    change base + 214#64 + 96#64 = base + 310#64
    rw [BitVec.add_assoc]
    rfl
  have h := signed_prefix b l.stable l.image 72 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 96 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 310 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch80 (b : Boundary p s base state stop) (l : Live p s base t 80)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 80]
      (if x.toInt < (0#64).toInt then jumpAdvanced base 80 t (sitePC base 96) else fallthrough base 80 t) := by
  have target : sitePC base 80 + sign_extend (m := 64) (64#13) = sitePC base 96 := by
    change base + 246#64 + 64#64 = base + 310#64
    rw [BitVec.add_assoc]
    rfl
  have h := signed_prefix b l.stable l.image 80 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 64 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 310 b.even (by decide))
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


theorem branch93 (b : Boundary p s base state stop) (l : Live p s base t 93) :
    Prefix p base stop state t [event base 93] (jumpAdvanced base 93 t (sitePC base 101)) := by
  rw [← observe_quiet _ _ _ (by decide)]
  apply instruction_prefix b l.stable l.image 93 l.pc ?_ (read_put _ _ _)
  intro writes allowed
  let u := prepared base 93 (applyPeerWrites t writes)
  have stable : Stable p s u :=
    ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
  have atPC : u.regs.get? .PC = some (sitePC base 93) := by
    rw [show u.regs = _ from prepared_regs_peers base 93 t writes,prepared,
      read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
    exact l.pc
  have nextPC : u.regs.get? .nextPC = some (sequentialTarget base 93) := by
    rw [show u.regs = _ from prepared_regs_peers base 93 t writes,prepared,read_put]
  have target : sitePC base 93 + sign_extend (m := 64) (32#21) = sitePC base 101 := by
    change base + 298#64 + 32#64 = base + 330#64
    rw [BitVec.add_assoc];rfl
  have aligned : Sail.BitVec.access (sitePC base 93 + sign_extend (m := 64) (32#21)) 0 = 0#1 := by
    rw [target]
    exact evenOffset base 330 b.even (by decide)
  have h := execute_unlinked_jump u _ _ 32#21 atPC nextPC aligned (b.profile _ stable).1
  rw [target] at h
  simpa only [u,prepared,put_peers] using h

theorem branch95 (b : Boundary p s base state stop) (l : Live p s base t 95) :
    Prefix p base stop state t [event base 95] (jumpAdvanced base 95 t (sitePC base 100)) := by
  rw [← observe_quiet _ _ _ (by decide)]
  apply instruction_prefix b l.stable l.image 95 l.pc ?_ (read_put _ _ _)
  intro writes allowed
  let u := prepared base 95 (applyPeerWrites t writes)
  have stable : Stable p s u :=
    ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
  have atPC : u.regs.get? .PC = some (sitePC base 95) := by
    rw [show u.regs = _ from prepared_regs_peers base 95 t writes,prepared,
      read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
    exact l.pc
  have nextPC : u.regs.get? .nextPC = some (sequentialTarget base 95) := by
    rw [show u.regs = _ from prepared_regs_peers base 95 t writes,prepared,read_put]
  have target : sitePC base 95 + sign_extend (m := 64) (20#21) = sitePC base 100 := by
    change base + 306#64 + 20#64 = base + 326#64
    rw [BitVec.add_assoc];rfl
  have aligned : Sail.BitVec.access (sitePC base 95 + sign_extend (m := 64) (20#21)) 0 = 0#1 := by
    rw [target]
    exact evenOffset base 326 b.even (by decide)
  have h := execute_unlinked_jump u _ _ 20#21 atPC nextPC aligned (b.profile _ stable).1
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


def invoked66 (base : Address) (t : Machine) :=
  put (put (put (prepared base 66 t) .nextPC (sockaddrBase base)) .x1 (base+194#64)) .PC (sockaddrBase base)

theorem callStep66 (b : Boundary p s base state stop) (l : Live p s base t 66) :
    Prefix p base stop state t [event base 66] (invoked66 base t) := by
  rw [← observe_quiet _ _ _ (by decide)]
  unfold invoked66
  apply instruction_prefix b l.stable l.image 66 l.pc
  · intro writes allowed
    let u := prepared base 66 (applyPeerWrites t writes)
    have stable : Stable p s u :=
      ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
    have atPC : u.regs.get? .PC = some (sitePC base 66) := by
      rw [show u.regs = _ from prepared_regs_peers base 66 t writes,prepared,
        read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact l.pc
    have nextPC : u.regs.get? .nextPC = some (base+194#64) := by
      rw [show u.regs = _ from prepared_regs_peers base 66 t writes,prepared,read_put]
      change some (base + 190#64 + 4#64) = some (base + 194#64)
      rw [BitVec.add_assoc];rfl
    have target : sitePC base 66 + (2095202#21).signExtend 64 = sockaddrBase base := by
      change base + 190#64 + 18446744073709549666#64 = base - 1760#64
      rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    have aligned : Sail.BitVec.access (sitePC base 66 + (2095202#21).signExtend 64) 0 = 0#1 := by
      rw [target,sockaddrBase,BitVec.sub_eq_add_neg]
      exact evenOffset base 18446744073709549856 b.even (by decide)
    have h := execute_call u (sitePC base 66) (base+194#64) 2095202#21 atPC nextPC aligned (b.profile _ stable).1
    rw [target] at h
    simpa only [u,prepared,put_peers] using h
  · rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x1),read_put]

def invoked84 (base : Address) (t : Machine) :=
  put (put (put (prepared base 84 t) .nextPC (addressBase base)) .x1 (base+266#64)) .PC (addressBase base)

theorem callStep84 (b : Boundary p s base state stop) (l : Live p s base t 84) :
    Prefix p base stop state t [event base 84] (invoked84 base t) := by
  rw [← observe_quiet _ _ _ (by decide)]
  unfold invoked84
  apply instruction_prefix b l.stable l.image 84 l.pc
  · intro writes allowed
    let u := prepared base 84 (applyPeerWrites t writes)
    have stable : Stable p s u :=
      ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
    have atPC : u.regs.get? .PC = some (sitePC base 84) := by
      rw [show u.regs = _ from prepared_regs_peers base 84 t writes,prepared,
        read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact l.pc
    have nextPC : u.regs.get? .nextPC = some (base+266#64) := by
      rw [show u.regs = _ from prepared_regs_peers base 84 t writes,prepared,read_put]
      change some (base + 262#64 + 4#64) = some (base + 266#64)
      rw [BitVec.add_assoc];rfl
    have target : sitePC base 84 + (2095242#21).signExtend 64 = addressBase base := by
      change base + 262#64 + 18446744073709549706#64 = base - 1648#64
      rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    have aligned : Sail.BitVec.access (sitePC base 84 + (2095242#21).signExtend 64) 0 = 0#1 := by
      rw [target,addressBase,BitVec.sub_eq_add_neg]
      exact evenOffset base 18446744073709549968 b.even (by decide)
    have h := execute_call u (sitePC base 84) (base+266#64) 2095242#21 atPC nextPC aligned (b.profile _ stable).1
    rw [target] at h
    simpa only [u,prepared,put_peers] using h
  · rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x1),read_put]

end Libp2p.ShellBind.RISCV64
