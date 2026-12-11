import Proofs.PeerOtherRISCV64Boundary

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- A finite verified prefix composes with the continuation at its actual final PC. -/
def Prefix (base stop : Address) (before : Machine) (trace : List Observation) (after : Machine) : Prop :=
  ∀ tail final, FirstReturn base stop after tail final →
    FirstReturn base stop before (trace ++ tail) final

theorem Prefix.nil (base stop : Address) (s : Machine) : Prefix base stop s [] s :=
  fun _ _ rest => rest

theorem Prefix.append {base stop : Address} {s t u : Machine} {a b : List Observation}
    (left : Prefix base stop s a t) (right : Prefix base stop t b u) :
    Prefix base stop s (a ++ b) u := by
  intro tail final rest
  rw [List.append_assoc]
  exact left _ _ (right _ _ rest)

def siteObservation (base : Address) (index : Fin 20) (s : Machine) : Observation :=
  observe base (siteAt index) s

theorem instruction_prefix {placement : Placement} {s t updated : Machine}
    {base state query output stop target : Address} {extent table count : Nat}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC base i))
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i t) =
      .ok (.Retire_Success ()) updated)
    (next : updated.regs.get? .nextPC = some target) :
    Prefix base stop t [siteObservation base i t] (put updated .PC target) :=
  fun _ _ rest => step_for_boundary boundary stable image (siteAt_mem i) pc effect next rest

theorem read_x0 (t : Machine) : (rX_bits (.Regidx 0)).run t = .ok 0#64 t := rfl

theorem stable_written {placement : Placement} {s t : Machine} {base : Address}
    {i : Fin 20} {r : Register} (v : RegisterType r)
    (changed : volatile r = true) (stable : Stable placement s t) :
    Stable placement s (writeAdvanced base i t r v) :=
  ((stable.put .nextPC _ rfl).put r v changed).put .PC _ rfl

theorem read_written_same (base : Address) (i : Fin 20) (s : Machine) (r : Register)
    (v : RegisterType r) (notPC : r ≠ .PC) :
    (writeAdvanced base i s r v).regs.get? r = some v := by
  rw [writeAdvanced, finishAt, read_put_other _ _ _ _ notPC, read_put]

theorem read_written_other (base : Address) (i : Fin 20) (s : Machine) (r target : Register)
    (v : RegisterType target) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) (other : r ≠ target) :
    (writeAdvanced base i s target v).regs.get? r = s.regs.get? r := by
  rw [writeAdvanced, finishAt, read_put_other _ _ _ _ notPC,
    read_put_other _ _ _ _ other, prepared, read_put_other _ _ _ _ notNext]

theorem write_prefix {placement : Placement} {s t : Machine} {base state query output stop : Address}
    {extent table count : Nat}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC base i))
    (r : Register) (v : RegisterType r) (notNext : Register.nextPC ≠ r)
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i t) =
      .ok (.Retire_Success ()) (put (prepared base i t) r v)) :
    Prefix base stop t [siteObservation base i t] (writeAdvanced base i t r v) :=
  instruction_prefix boundary stable image i pc effect
    (by simp only [read_put_other _ _ _ _ notNext, prepared, read_put])

def jumpAdvanced (base : Address) (i : Fin 20) (s : Machine) (target : Address) : Machine :=
  put (put (prepared base i s) .nextPC target) .PC target

def fallthrough (base : Address) (i : Fin 20) (s : Machine) : Machine :=
  put (prepared base i s) .PC (sequentialTarget base i)

theorem stable_jump {placement : Placement} {s t : Machine} {base target : Address} {i : Fin 20}
    (stable : Stable placement s t) : Stable placement s (jumpAdvanced base i t target) :=
  ((stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl

theorem stable_fallthrough {placement : Placement} {s t : Machine} {base : Address} {i : Fin 20}
    (stable : Stable placement s t) : Stable placement s (fallthrough base i t) :=
  (stable.put .nextPC _ rfl).put .PC _ rfl

/-- Branches change only the native PC and next-PC metadata. -/
theorem branch_prefix {placement : Placement} {s t : Machine} {base state query output stop target : Address}
    {extent table count : Nat}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC base i))
    (left right : regidx) (x y : Address) (equal : Bool) (immediate : BitVec 13)
    (encoded : (siteAt i).scalar = .BTYPE (immediate, right, left, if equal then .BEQ else .BNE))
    (readLeft : (rX_bits left).run (prepared base i t) = .ok x (prepared base i t))
    (readRight : (rX_bits right).run (prepared base i t) = .ok y (prepared base i t))
    (targetPC : sitePC base i + sign_extend (m := 64) immediate = target)
    (targetEven : Sail.BitVec.access target 0 = 0#1) :
    Prefix base stop t [siteObservation base i t]
      (if ((x == y) == equal) then jumpAdvanced base i t target else fallthrough base i t) := by
  have ready : Stable placement s (prepared base i t) := stable.put .nextPC _ rfl
  have nextPC : (prepared base i t).regs.get? .PC = some (sitePC base i) := by
    simpa only [prepared, read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)] using pc
  have step := branch (prepared base i t) left right equal x y (sitePC base i) target immediate
    nextPC readLeft readRight targetPC targetEven (boundary.profile _ ready).1
  rw [← encoded] at step
  by_cases taken : ((x == y) == equal) = true
  · rw [if_pos taken] at step ⊢
    exact instruction_prefix boundary stable image i pc step (read_put _ _ _)
  · rw [if_neg taken] at step ⊢
    exact instruction_prefix boundary stable image i pc step (read_put _ _ _)

theorem constant_prefix {placement : Placement} {s t : Machine} {base state query output stop : Address}
    {extent table count : Nat}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC base i))
    (dst : regidx) (reg : Register) (notNext : Register.nextPC ≠ reg)
    (width : RegisterType reg = Address) (imm : BitVec 12)
    (encoded : (siteAt i).scalar = .ITYPE (imm, .Regidx 0, dst, .ADDI))
    (sets : ∀ (machine : Machine) (v : Address),
      (wX_bits dst v).run machine = .ok () (put machine reg (width.symm ▸ v))) :
    Prefix base stop t [siteObservation base i t]
      (writeAdvanced base i t reg (width.symm ▸ sign_extend (m := 64) imm)) := by
  apply write_prefix boundary stable image i pc reg _ notNext
  rw [encoded]
  exact constant _ _ _ _ (sets _ _)

theorem jump_prefix {placement : Placement} {s t : Machine} {base state query output stop dest : Address}
    {extent table count : Nat}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC base i))
    (imm : BitVec 21) (encoded : (siteAt i).scalar = .JAL (imm, .Regidx 0))
    (target : sitePC base i + sign_extend (m := 64) imm = dest)
    (aligned : Sail.BitVec.access dest 0 = 0#1) :
    Prefix base stop t [siteObservation base i t] (jumpAdvanced base i t dest) := by
  let u := prepared base i t
  have profile := boundary.profile u (stable.put .nextPC _ rfl)
  have atPC : u.regs.get? .PC = some (sitePC base i) := by
    simpa only [u, prepared, read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)] using pc
  have jump := Libp2p.VarintLength.RISCV64.execute_relative_jump u (sitePC base i)
    (sequentialTarget base i) dest imm atPC (read_put _ _ _) target aligned ⟨profile.1, profile.2⟩
  have effect : (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u .nextPC dest) := by
    rw [encoded]
    exact jump
  exact instruction_prefix boundary stable image i pc effect (read_put _ _ _)

theorem field_prefix {placement : Placement} {s t : Machine} {base state query output stop address ptr : Address}
    {extent table count : Nat}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC base i))
    (dst src : regidx) (offset : BitVec 12)
    (encoded : (siteAt i).scalar = .LOAD (offset, src, dst, false, 8))
    (location : ptr + sign_extend (m := 64) offset = address)
    (loan : Borrowed state query table count address 8) (aligned : address.toNat % 8 = 0)
    (source : (rX_bits src).run (prepared base i t) = .ok ptr (prepared base i t))
    (target : Register) (width : RegisterType target = Address) (notNext : Register.nextPC ≠ target)
    (sets : ∀ (machine : Machine) (value : Address),
      (wX_bits dst value).run machine = .ok () (put machine target (width.symm ▸ value))) :
    Prefix base stop t [siteObservation base i t] (writeAdvanced base i t target
      (width.symm ▸ mappedBytes (placement.view t) address 8)) := by
  let before := prepared base i t
  have ready : Stable placement s before := stable.put .nextPC _ rfl
  have read := load64_for_boundary boundary ready loan aligned src source location
  change (vmem_read src (sign_extend (m := 64) offset) 8 (.Load .Data) false false false).run before =
    .ok (.Ok (mappedBytes (placement.view t) address 8)) before at read
  apply write_prefix boundary stable image i pc target _ notNext
  rw [encoded]
  exact load64 _ _ _ _ _ _ read (sets _ _)

end Libp2p.PeerOther.RISCV64
