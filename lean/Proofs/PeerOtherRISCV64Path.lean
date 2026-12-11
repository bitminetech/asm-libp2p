import Proofs.PeerOtherRISCV64Locality

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)

/-- A verified prefix can be composed before any continuation under the same peer permissions. -/
def Prefix (p : Placement) (base stop state query output : Address) (table count : Nat)
    (before : Machine) (trace : List Observation) (after : Machine) : Prop :=
  ∀ tail final, ClosedExecution base stop (PeerSafe p base state query output stop table count) after tail final →
    ClosedExecution base stop (PeerSafe p base state query output stop table count) before (trace ++ tail) final

theorem Prefix.append {p : Placement} {base stop state query output : Address} {table count : Nat}
    {s t u : Machine} {a b : List Observation}
    (left : Prefix p base stop state query output table count s a t)
    (right : Prefix p base stop state query output table count t b u) :
    Prefix p base stop state query output table count s (a ++ b) u := by
  intro tail final rest
  rw [List.append_assoc]
  exact left _ _ (right _ _ rest)

def siteObservation (base : Address) (index : Fin 20) (s : Machine) : Observation :=
  observe base (siteAt index) s

theorem instruction_prefix {p : Placement} {s t updated : Machine}
    {base state query output stop target : Address} {extent table count : Nat}
    (boundary : Boundary p s base state query output stop extent table count)
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC base i))
    (effect : ∀ writes, (∀ w ∈ writes, PeerSafe p base state query output stop table count w.1) →
      (executeScalar (siteAt i).scalar).run (prepared base i (applyPeerWrites t writes)) =
        .ok (.Retire_Success ()) (applyPeerWrites updated writes))
    (next : updated.regs.get? .nextPC = some target) :
    Prefix p base stop state query output table count t [siteObservation base i t] (put updated .PC target) := by
  intro trace final tail
  apply ClosedExecution.next ?_ tail
  intro writes safe
  obtain ⟨stable', loaded⟩ := local_context stable image writes safe
  have pc' : (applyPeerWrites t writes).regs.get? .PC = some (sitePC base i) := by
    simpa only [applyPeerWrites_regs] using pc
  have next' : (applyPeerWrites updated writes).regs.get? .nextPC = some target := by
    simpa only [applyPeerWrites_regs] using next
  have stepped := actual_step boundary stable' loaded i pc' (effect writes safe) next'
  rw [put_peers] at stepped
  simpa only [observe_peers, siteObservation] using stepped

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
    (effect : ∀ writes, (∀ w ∈ writes, PeerSafe placement base state query output stop table count w.1) →
      let u := prepared base i (applyPeerWrites t writes)
      (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) (put u r v)) :
    Prefix placement base stop state query output table count t
      [siteObservation base i t] (writeAdvanced base i t r v) := by
  apply instruction_prefix boundary stable image i pc ?_
    (by simp only [read_put_other _ _ _ _ notNext, prepared, read_put])
  intro writes safe
  simpa only [prepared, put_peers] using effect writes safe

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
    (readLeft : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits left).run u = .ok x u)
    (readRight : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits right).run u = .ok y u)
    (targetPC : sitePC base i + sign_extend (m := 64) immediate = target)
    (targetEven : Sail.BitVec.access target 0 = 0#1) :
    Prefix placement base stop state query output table count t [siteObservation base i t]
      (if ((x == y) == equal) then jumpAdvanced base i t target else fallthrough base i t) := by
  have execute (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe placement base state query output stop table count w.1) :
      let u := prepared base i (applyPeerWrites t writes)
      (executeScalar (siteAt i).scalar).run u =
        .ok (.Retire_Success ()) (if ((x == y) == equal) then put u .nextPC target else u) := by
    let u := prepared base i (applyPeerWrites t writes)
    have preserved := prepared_regs_peers base i t writes
    have ready : Stable placement s u :=
      ((local_context stable image writes safe).1).put .nextPC _ rfl
    have here : u.regs.get? .PC = some (sitePC base i) := by
      rw [show u.regs = _ from preserved, prepared, read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact pc
    rw [encoded]
    exact branch u left right equal x y (sitePC base i) target immediate
      here (readLeft u preserved) (readRight u preserved) targetPC targetEven (boundary.profile _ ready).1
  by_cases taken : ((x == y) == equal) = true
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
    Prefix placement base stop state query output table count t [siteObservation base i t]
      (writeAdvanced base i t reg (width.symm ▸ sign_extend (m := 64) imm)) := by
  apply write_prefix boundary stable image i pc reg _ notNext
  intro writes allowed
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
    Prefix placement base stop state query output table count t [siteObservation base i t] (jumpAdvanced base i t dest) := by
  apply instruction_prefix boundary stable image i pc ?_ (read_put _ _ _)
  intro writes safe
  let u := prepared base i (applyPeerWrites t writes)
  have regs := prepared_regs_peers base i t writes
  have ready : Stable placement s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have profile := boundary.profile u ready
  have atPC : u.regs.get? .PC = some (sitePC base i) := by
    rw [show u.regs = _ from regs, prepared, read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
    exact pc
  have jump := Libp2p.VarintLength.RISCV64.execute_relative_jump u (sitePC base i)
    (sequentialTarget base i) dest imm atPC (read_put _ _ _) target aligned ⟨profile.1, profile.2⟩
  rw [encoded]
  simpa only [u, prepared, put_peers] using jump

theorem field_prefix {placement : Placement} {s t : Machine} {base state query output stop address ptr : Address}
    {extent table count : Nat}
    (boundary : Boundary placement s base state query output stop extent table count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 20) (pc : t.regs.get? .PC = some (sitePC base i))
    (dst src : regidx) (offset : BitVec 12)
    (encoded : (siteAt i).scalar = .LOAD (offset, src, dst, false, 8))
    (location : ptr + sign_extend (m := 64) offset = address)
    (loan : Borrowed state query table count address 8) (aligned : address.toNat % 8 = 0)
    (source : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok ptr u)
    (target : Register) (width : RegisterType target = Address) (notNext : Register.nextPC ≠ target)
    (sets : ∀ (machine : Machine) (value : Address),
      (wX_bits dst value).run machine = .ok () (put machine target (width.symm ▸ value))) :
    Prefix placement base stop state query output table count t [siteObservation base i t] (writeAdvanced base i t target
      (width.symm ▸ mappedBytes (placement.view t) address 8)) := by
  apply write_prefix boundary stable image i pc target _ notNext
  intro writes safe
  let before := prepared base i (applyPeerWrites t writes)
  have ready : Stable placement s before := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have read := load64_for_boundary boundary ready loan aligned src
    (source before (prepared_regs_peers base i t writes)) location
  change (vmem_read src (sign_extend (m := 64) offset) 8 (.Load .Data) false false false).run before =
    .ok (.Ok (mappedBytes (placement.view (applyPeerWrites t writes)) address 8)) before at read
  rw [mappedBytes_peers placement t address 8 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at read
  rw [encoded]
  exact load64 _ _ _ _ _ _ read (sets _ _)

end Libp2p.PeerOther.RISCV64
