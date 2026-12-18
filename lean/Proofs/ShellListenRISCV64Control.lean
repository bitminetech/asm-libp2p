import Proofs.ShellEntryRISCV64Steps
import Proofs.ShellListenRISCV64Return
namespace Libp2p.ShellListen.RISCV64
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
    (i : Fin 105) (pc : t.regs.get? .PC = some (sitePC base i))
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



theorem branch19 (b : Boundary p s base state stop) (l : Live p s base t 19)
    {x y : Address} (rc : t.regs.get? .x5 = some x)
    (rhs : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 19]
      (if y.toNat ≤ x.toNat then jumpAdvanced base 19 t (sitePC base 94) else fallthrough base 19 t) := by
  have target : sitePC base 19 + sign_extend (m := 64) (260#13) = sitePC base 94 := by
    change base + 52#64 + 260#64 = base + 312#64
    rw [BitVec.add_assoc]
    rfl
  have h := above_prefix b l.stable l.image 19 l.pc (.Regidx 5) (.Regidx 6)
    x y 260 rfl
    (fun u regs => reg5 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg6 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 312 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch23 (b : Boundary p s base state stop) (l : Live p s base t 23)
    {x y : Address} (rc : t.regs.get? .x5 = some x)
    (rhs : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 23]
      (if x ≠ y then jumpAdvanced base 23 t (sitePC base 25) else fallthrough base 23 t) := by
  have target : sitePC base 23 + sign_extend (m := 64) (6#13) = sitePC base 25 := by
    change base + 64#64 + 6#64 = base + 70#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 23 l.pc (.Regidx 5) (.Regidx 6)
    x y 6 rfl
    (fun u regs => reg5 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg6 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 70 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch31 (b : Boundary p s base state stop) (l : Live p s base t 31)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 31]
      (if x.toInt < (0#64).toInt then jumpAdvanced base 31 t (sitePC base 88) else fallthrough base 31 t) := by
  have target : sitePC base 31 + sign_extend (m := 64) (198#13) = sitePC base 88 := by
    change base + 90#64 + 198#64 = base + 288#64
    rw [BitVec.add_assoc]
    rfl
  have h := signed_prefix b l.stable l.image 31 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 198 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 288 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch43 (b : Boundary p s base state stop) (l : Live p s base t 43)
    {x y : Address} (rc : t.regs.get? .x20 = some x)
    (rhs : t.regs.get? .x5 = some y) :
    Prefix p base stop state t [event base 43]
      (if x ≠ y then jumpAdvanced base 43 t (sitePC base 53) else fallthrough base 43 t) := by
  have target : sitePC base 43 + sign_extend (m := 64) (28#13) = sitePC base 53 := by
    change base + 120#64 + 28#64 = base + 148#64
    rw [BitVec.add_assoc]
    rfl
  have h := bne_prefix b l.stable l.image 43 l.pc (.Regidx 20) (.Regidx 5)
    x y 28 rfl
    (fun u regs => reg20 u _ (prep_read rc regs (by decide)))
    (fun u regs => reg5 u _ (prep_read rhs regs (by decide)))
    target (evenOffset base 148 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch62 (b : Boundary p s base state stop) (l : Live p s base t 62)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 62]
      (if x.toInt < (0#64).toInt then jumpAdvanced base 62 t (sitePC base 90) else fallthrough base 62 t) := by
  have target : sitePC base 62 + sign_extend (m := 64) (112#13) = sitePC base 90 := by
    change base + 184#64 + 112#64 = base + 296#64
    rw [BitVec.add_assoc]
    rfl
  have h := signed_prefix b l.stable l.image 62 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 112 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 296 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch67 (b : Boundary p s base state stop) (l : Live p s base t 67)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 67]
      (if x.toInt < (0#64).toInt then jumpAdvanced base 67 t (sitePC base 90) else fallthrough base 67 t) := by
  have target : sitePC base 67 + sign_extend (m := 64) (92#13) = sitePC base 90 := by
    change base + 204#64 + 92#64 = base + 296#64
    rw [BitVec.add_assoc]
    rfl
  have h := signed_prefix b l.stable l.image 67 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 92 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 296 b.even (by decide))
  rw [observe_quiet _ _ _ (by decide)] at h
  exact h

theorem branch75 (b : Boundary p s base state stop) (l : Live p s base t 75)
    {x : Address} (rc : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 75]
      (if x.toInt < (0#64).toInt then jumpAdvanced base 75 t (sitePC base 90) else fallthrough base 75 t) := by
  have target : sitePC base 75 + sign_extend (m := 64) (60#13) = sitePC base 90 := by
    change base + 236#64 + 60#64 = base + 296#64
    rw [BitVec.add_assoc]
    rfl
  have h := signed_prefix b l.stable l.image 75 l.pc (.Regidx 10) (.Regidx 0)
    x 0#64 60 rfl
    (fun u regs => reg10 u _ (prep_read rc regs (by decide)))
    (fun u _ => read_x0 u)
    target (evenOffset base 296 b.even (by decide))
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


theorem branch87 (b : Boundary p s base state stop) (l : Live p s base t 87) :
    Prefix p base stop state t [event base 87] (jumpAdvanced base 87 t (sitePC base 95)) := by
  rw [← observe_quiet _ _ _ (by decide)]
  apply instruction_prefix b l.stable l.image 87 l.pc ?_ (read_put _ _ _)
  intro writes allowed
  let u := prepared base 87 (applyPeerWrites t writes)
  have stable : Stable p s u :=
    ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
  have atPC : u.regs.get? .PC = some (sitePC base 87) := by
    rw [show u.regs = _ from prepared_regs_peers base 87 t writes,prepared,
      read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
    exact l.pc
  have nextPC : u.regs.get? .nextPC = some (sequentialTarget base 87) := by
    rw [show u.regs = _ from prepared_regs_peers base 87 t writes,prepared,read_put]
  have target : sitePC base 87 + sign_extend (m := 64) (32#21) = sitePC base 95 := by
    change base + 284#64 + 32#64 = base + 316#64
    rw [BitVec.add_assoc];rfl
  have aligned : Sail.BitVec.access (sitePC base 87 + sign_extend (m := 64) (32#21)) 0 = 0#1 := by
    rw [target]
    exact evenOffset base 316 b.even (by decide)
  have h := execute_unlinked_jump u _ _ 32#21 atPC nextPC aligned (b.profile _ stable).1
  rw [target] at h
  simpa only [u,prepared,put_peers] using h

theorem branch89 (b : Boundary p s base state stop) (l : Live p s base t 89) :
    Prefix p base stop state t [event base 89] (jumpAdvanced base 89 t (sitePC base 94)) := by
  rw [← observe_quiet _ _ _ (by decide)]
  apply instruction_prefix b l.stable l.image 89 l.pc ?_ (read_put _ _ _)
  intro writes allowed
  let u := prepared base 89 (applyPeerWrites t writes)
  have stable : Stable p s u :=
    ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
  have atPC : u.regs.get? .PC = some (sitePC base 89) := by
    rw [show u.regs = _ from prepared_regs_peers base 89 t writes,prepared,
      read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
    exact l.pc
  have nextPC : u.regs.get? .nextPC = some (sequentialTarget base 89) := by
    rw [show u.regs = _ from prepared_regs_peers base 89 t writes,prepared,read_put]
  have target : sitePC base 89 + sign_extend (m := 64) (20#21) = sitePC base 94 := by
    change base + 292#64 + 20#64 = base + 312#64
    rw [BitVec.add_assoc];rfl
  have aligned : Sail.BitVec.access (sitePC base 89 + sign_extend (m := 64) (20#21)) 0 = 0#1 := by
    rw [target]
    exact evenOffset base 312 b.even (by decide)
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


def invoked56 (base : Address) (t : Machine) :=
  put (put (put (prepared base 56 t) .nextPC (sockaddrBase base)) .x1 (base+164#64)) .PC (sockaddrBase base)

theorem callStep56 (b : Boundary p s base state stop) (l : Live p s base t 56) :
    Prefix p base stop state t [event base 56] (invoked56 base t) := by
  rw [← observe_quiet _ _ _ (by decide)]
  unfold invoked56
  apply instruction_prefix b l.stable l.image 56 l.pc
  · intro writes allowed
    let u := prepared base 56 (applyPeerWrites t writes)
    have stable : Stable p s u :=
      ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
    have atPC : u.regs.get? .PC = some (sitePC base 56) := by
      rw [show u.regs = _ from prepared_regs_peers base 56 t writes,prepared,
        read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact l.pc
    have nextPC : u.regs.get? .nextPC = some (base+164#64) := by
      rw [show u.regs = _ from prepared_regs_peers base 56 t writes,prepared,read_put]
      change some (base + 160#64 + 4#64) = some (base + 164#64)
      rw [BitVec.add_assoc];rfl
    have target : sitePC base 56 + (2095584#21).signExtend 64 = sockaddrBase base := by
      change base + 160#64 + 18446744073709550048#64 = base - 1408#64
      rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    have aligned : Sail.BitVec.access (sitePC base 56 + (2095584#21).signExtend 64) 0 = 0#1 := by
      rw [target,sockaddrBase,BitVec.sub_eq_add_neg]
      exact evenOffset base 18446744073709550208 b.even (by decide)
    have h := execute_call u (sitePC base 56) (base+164#64) 2095584#21 atPC nextPC aligned (b.profile _ stable).1
    rw [target] at h
    simpa only [u,prepared,put_peers] using h
  · rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x1),read_put]

def invoked79 (base : Address) (t : Machine) :=
  put (put (put (prepared base 79 t) .nextPC (addressBase base)) .x1 (base+256#64)) .PC (addressBase base)

theorem callStep79 (b : Boundary p s base state stop) (l : Live p s base t 79) :
    Prefix p base stop state t [event base 79] (invoked79 base t) := by
  rw [← observe_quiet _ _ _ (by decide)]
  unfold invoked79
  apply instruction_prefix b l.stable l.image 79 l.pc
  · intro writes allowed
    let u := prepared base 79 (applyPeerWrites t writes)
    have stable : Stable p s u :=
      ((local_context l.stable l.image writes allowed).1).put .nextPC _ rfl
    have atPC : u.regs.get? .PC = some (sitePC base 79) := by
      rw [show u.regs = _ from prepared_regs_peers base 79 t writes,prepared,
        read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact l.pc
    have nextPC : u.regs.get? .nextPC = some (base+256#64) := by
      rw [show u.regs = _ from prepared_regs_peers base 79 t writes,prepared,read_put]
      change some (base + 252#64 + 4#64) = some (base + 256#64)
      rw [BitVec.add_assoc];rfl
    have target : sitePC base 79 + (2095604#21).signExtend 64 = addressBase base := by
      change base + 252#64 + 18446744073709550068#64 = base - 1296#64
      rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    have aligned : Sail.BitVec.access (sitePC base 79 + (2095604#21).signExtend 64) 0 = 0#1 := by
      rw [target,addressBase,BitVec.sub_eq_add_neg]
      exact evenOffset base 18446744073709550320 b.even (by decide)
    have h := execute_call u (sitePC base 79) (base+256#64) 2095604#21 atPC nextPC aligned (b.profile _ stable).1
    rw [target] at h
    simpa only [u,prepared,put_peers] using h
  · rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x1),read_put]

end Libp2p.ShellListen.RISCV64
