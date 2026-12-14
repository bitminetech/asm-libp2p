import Proofs.QEvDropARM64Return

namespace Libp2p.QEvDrop.ARM64

open Arm64
open VarintLength.ARM64 (ambient)

set_option linter.unusedSimpArgs false

private def frameView (s : State) : State :=
  ambient ((s.writeReg64 .sp 0).setStatus .Running)

private def preservesFrame (s t : State) : Prop :=
  frameView t = frameView s ∧
    ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 29 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

private theorem protected_trans {s t u : State} (a : preservesFrame s t) (b : preservesFrame t u) :
    preservesFrame s u := ⟨b.1.trans a.1, fun i low high => (b.2 i low high).trans (a.2 i low high)⟩

private theorem frameView_gpr (s : State) (reg : Reg) (value : Addr) :
    frameView (s.writeReg64 reg value) = frameView s := by
  cases reg with
  | gpr i => by_cases z : i = 31#5 <;> simp [frameView, ambient, State.writeReg64, State.setStatus, z]
  | sp => rfl
  | xzr => rfl

private theorem write_gpr (s : State) (r i : BitVec 5) (v : Addr) (apart : i ≠ r) :
    (s.writeReg64 (.gpr r) v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  by_cases z : r = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, apart, z]

private theorem outside_regs {i r : BitVec 5} (lo : 19 ≤ i.toNat) (hi : i.toNat < 29)
    (used : r.toNat < 19 ∨ 29 ≤ r.toNat) : i ≠ r := by
  intro eq
  rw [eq] at lo hi
  omega

private theorem protected_gpr (s : State) (r : BitVec 5) (v : Addr)
    (used : r.toNat < 19 ∨ 29 ≤ r.toNat) :
    preservesFrame s (s.writeReg64 (.gpr r) v) :=
  ⟨frameView_gpr s _ _, fun _ low high => write_gpr _ _ _ _ (outside_regs low high used)⟩

private theorem protected_sp (s : State) (v : Addr) : preservesFrame s (s.writeReg64 .sp v) :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem protected_pc (s : State) (v : Addr) : preservesFrame s (s.setPC v) :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem protected_advance (s : State) : preservesFrame s s.advancePC :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem protected_mem (s : State) (v : Memory) : preservesFrame s (s.setMem v) :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem protected_flags (s : State) (p : PState) : preservesFrame s (s.setPState p) :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem protected_reflexive (s : State) : preservesFrame s s := ⟨rfl, fun _ _ _ => rfl⟩

private theorem protected_write (s : State) (r : Reg) (v : Addr)
    (used : match r with | .gpr i => i.toNat < 19 ∨ 29 ≤ i.toNat | _ => True) :
    preservesFrame s (s.writeReg64 r v) := by
  cases r with
  | gpr i => exact protected_gpr _ _ _ used
  | sp => exact protected_sp _ _
  | xzr => exact protected_reflexive _

private theorem scan_tail_kept (s : State) (i : Nat) : preservesFrame s (scanEffect i s) := by
  unfold scanEffect
  split
  · split
    · exact protected_pc _ _
    · exact protected_advance _
  · exact protected_trans (protected_flags _ _) (protected_advance _)
  · split
    · exact protected_pc _ _
    · exact protected_advance _
  · exact protected_trans (protected_write _ .x6 _ (by decide)) (protected_advance _)
  · exact protected_trans (protected_write _ .x3 _ (by decide)) (protected_advance _)
  · exact protected_trans (protected_write _ .x1 _ (by decide)) (protected_advance _)
  · exact protected_pc _ _
  · exact protected_reflexive _

private theorem scan_preserves (s : State) (indices : List Nat) : preservesFrame s (roll s indices) := by
  induction indices generalizing s with
  | nil => exact protected_reflexive _
  | cons i rest ih => exact protected_trans (scan_tail_kept s i) (ih _)

private theorem setup_preserves (base : Addr) (s : State) (records : Events) (accepted : Nat) :
    preservesFrame s (setupState base s records accepted 6) := by
  unfold setupState
  simp only [show ¬ 6 = 0 by decide, if_false, show 2 ≤ 6 by decide, show 3 ≤ 6 by decide,
    show 4 ≤ 6 by decide, show 5 ≤ 6 by decide, show 6 ≤ 6 by decide, if_true]
  exact protected_trans (protected_sp _ _) (protected_trans (protected_write _ .x29 _ (by decide))
    (protected_trans (protected_write _ .x1 _ (by decide))
      (protected_trans (protected_write _ .x4 _ (by decide))
        (protected_trans (protected_write _ .x5 _ (by decide))
          (protected_trans (protected_write _ .x3 _ (by decide))
            (protected_trans (protected_mem _ _) (protected_pc _ _)))))))

private theorem setup_job_preserves (base : Addr) (s scanned : State) (records : Events) (accepted : Nat) :
    preservesFrame scanned (prepareState base s scanned records accepted 29) := by
  unfold prepareState
  simp only [show ¬ 29 ≤ 13 by decide, if_false, show 16 ≤ 29 by decide, show 17 ≤ 29 by decide,
    show 18 ≤ 29 by decide, show 27 ≤ 29 by decide, show 28 ≤ 29 by decide, show 29 ≤ 29 by decide, if_true]
  exact protected_trans (protected_write _ .x4 _ (by decide))
    (protected_trans (protected_write _ .x3 _ (by decide))
      (protected_trans (protected_write _ .x2 _ (by decide))
        (protected_trans (protected_write _ .x6 _ (by decide))
          (protected_trans (protected_write _ .x0 _ (by decide))
            (protected_trans (protected_write _ .x1 _ (by decide))
              (protected_trans (protected_write _ .lr _ (by decide))
                (protected_trans (protected_mem _ _) (protected_pc _ _))))))))

private theorem copy_preserves {s t : State} (copy : Copy.ARM64.Preserves s t) : preservesFrame s t := by
  have view := congrArg (fun state : State => state.writeReg64 .sp 0) copy.1
  exact ⟨view, fun i low _ => copy.2 i (by omega)⟩

theorem serial_abi {base original records accepted} (e : Entry base original records accepted) :
    ∃ t, Retires base (trace base original records accepted) original t ∧
      ABI original t ∧ ambient t = ambient original := by
  obtain ⟨scanned, returned, body, position, running, _, keep, prepared, _, _, memory, readyStack, scanState⟩ :=
    through_copy e
  let ready := prepareState base original scanned records accepted 29
  have stack : returned.sp = frame original := by
    have view := congrArg State.sp keep.1
    exact view.trans readyStack
  have reload := return_exec e position running stack (by rw [memory, prepared])
  let t := (((returned.writeReg64 .x29 (original.readReg64 .x29)).writeReg64 .lr
    (original.readReg64 .lr)).writeReg64 .sp original.sp).setPC (original.readReg64 .lr)
  have before : preservesFrame original scanned := scanState ▸
    protected_trans (setup_preserves base original records accepted) (scan_preserves _ _)
  have after : preservesFrame original returned :=
    protected_trans (protected_trans before (setup_job_preserves base original scanned records accepted))
      (copy_preserves keep)
  have final : preservesFrame original t :=
    protected_trans after (protected_trans (protected_write _ .x29 _ (by decide))
      (protected_trans (protected_write _ .lr _ (by decide))
        (protected_trans (protected_sp _ _) (protected_pc _ _))))
  have live : t.status = original.status := running.trans e.running.symm
  have regs (i : BitVec 5) (low : 19 ≤ i.toNat) :
      t.readReg64 (.gpr i) = original.readReg64 (.gpr i) := by
    by_cases high : i.toNat < 29
    · exact final.2 i low high
    · have bound := i.isLt
      have options : i.toNat = 29 ∨ i.toNat = 30 ∨ i.toNat = 31 := by omega
      rcases options with opt | opt | opt
      · have a : i = 29#5 := BitVec.eq_of_toNat_eq opt
        subst i
        simp [t, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.x29, Reg.lr]
      · have a : i = 30#5 := BitVec.eq_of_toNat_eq opt
        subst i
        simp [t, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.x29, Reg.lr]
      · have a : i = 31#5 := BitVec.eq_of_toNat_eq opt
        subst i
        rfl
  have ambientKept : ambient t = ambient original := by
    have view := congrArg (fun u : State => (u.writeReg64 .sp original.sp).setStatus original.status) final.1
    have restoredStack : t.sp = original.sp := rfl
    simpa [frameView, ambient, State.setStatus, State.writeReg64, live, restoredStack] using view
  exact ⟨t, body.append reload, ⟨rfl, rfl, live, regs⟩, ambientKept⟩

end Libp2p.QEvDrop.ARM64
