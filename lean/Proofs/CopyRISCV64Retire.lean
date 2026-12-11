import Proofs.CopyRISCV64Memory

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM (read_put read_put_other run_link_return run_bind run_pure run_read permit_jump)
open Discv5.Baseline (Address)

def staged (base : Address) (i : Index) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base i)

theorem retireBranch {i target : Index} {disp : BitVec 13} {left right : regidx}
    {pred : BitVec 64 → BitVec 64 → Prop} (which : Branch i disp left right target pred)
    {s : Machine} {base x y : Address} [Decidable (pred x y)]
    (pc : s.regs.get? .PC = some (sitePC base i))
    (readLeft : (rX_bits left).run (staged base i s) = .ok x (staged base i s))
    (readRight : (rX_bits right).run (staged base i s) = .ok y (staged base i s))
    (even : Sail.BitVec.access (sitePC base target) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s)) :
    (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s =
      .ok true (if pred x y then
        put (put (staged base i s) .nextPC (sitePC base target)) .PC (sitePC base target)
        else put (staged base i s) .PC (sequentialTarget base i)) := by
  have stagedPC : (staged base i s).regs.get? .PC = some (sitePC base i) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans pc
  have effect := branchEffect which stagedPC readLeft readRight even compressed
  by_cases taken : pred x y
  · rw [if_pos taken] at effect ⊢
    exact retire_site (siteMember i) _ _ pc effect (read_put _ .nextPC _)
  · rw [if_neg taken] at effect ⊢
    exact retire_site (siteMember i) _ _ pc effect (read_put _ .nextPC _)

inductive JumpBack : Index → Index → Prop where
  | word : JumpBack 33 27
  | byte : JumpBack 40 34

theorem jumpBackTarget {i j : Index} {base : Address} (which : JumpBack i j) :
    sitePC base i + sign_extend (m := 64) (2097134 : BitVec 21) = sitePC base j := by
  cases which <;> simp only [sitePC, BitVec.add_assoc] <;> rfl

theorem retireJumpBack {i j : Index} (which : JumpBack i j) {s : Machine} {base : Address}
    (pc : s.regs.get? .PC = some (sitePC base i))
    (even : Sail.BitVec.access (sitePC base j) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s)) :
    (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s =
      .ok true (put (put (staged base i s) .nextPC (sitePC base j)) .PC (sitePC base j)) := by
  let a := staged base i s
  let next := sequentialTarget base i
  have before : a.regs.get? .PC = some (sitePC base i) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans pc
  have nr : (get_next_pc ()).run a = .ok next a := run_read a .nextPC next (read_put _ _ _)
  have zeroWrite (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have effect : (execute_JAL 2097134 (.Regidx 0)).run a =
      .ok (.Retire_Success ()) (put a .nextPC (sitePC base j)) := by
    simp only [execute_JAL, run_bind, run_pure, nr, run_read a .PC _ before,
      jumpBackTarget which, permit_jump a _ even compressed, zeroWrite]
  have scalar : executeScalar (siteAt i).scalar = execute_JAL 2097134 (.Regidx 0) := by
    cases which <;> rfl
  exact retire_site (siteMember i) _ _ pc (scalar.symm ▸ effect) (read_put _ .nextPC _)

inductive Return : Index → Prop where
  | success : Return 42
  | tooSmall : Return 44
  | invalid : Return 46

theorem retireReturn {i : Index} (which : Return i) {s : Machine} {base target : Address}
    (pc : s.regs.get? .PC = some (sitePC base i)) (link : s.regs.get? .x1 = some target)
    (even : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (staged base i s) = .ok false (staged base i s)) :
    (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s =
      .ok true (put (put (staged base i s) .nextPC target) .PC target) := by
  have source : (staged base i s).regs.get? .x1 = some target :=
    (read_put_other s .nextPC .x1 _ (by decide)).trans link
  have effect := run_link_return (staged base i s) target (sequentialTarget base i)
    source (read_put _ _ _) even compressed landing
  have scalar : executeScalar (siteAt i).scalar = execute_JALR 0 (.Regidx 1) (.Regidx 0) := by
    cases which <;> rfl
  exact retire_site (siteMember i) _ _ pc (scalar.symm ▸ effect) (read_put _ .nextPC _)

end Libp2p.Copy.RISCV64
