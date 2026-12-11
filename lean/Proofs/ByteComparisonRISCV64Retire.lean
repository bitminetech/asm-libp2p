import Proofs.ByteComparisonRISCV64Branches
import Proofs.ByteComparisonRISCV64Memory

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.Copy.RISCV64 (executeScalar)
open Discv5.RISCV64.LinuxRAM (put read_put read_put_other run_link_return run_bind run_pure run_read permit_jump)
open Discv5.Baseline (Address)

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

inductive Jump : Index → BitVec 21 → Prop where
  | success : Jump 17 10
  | rejected : Jump 19 6

theorem jumpTarget {i : Index} {disp : BitVec 21} {base : Address} (which : Jump i disp) :
    sitePC base i + sign_extend (m := 64) disp = sitePC base 21 := by
  cases which <;> simp only [sitePC, BitVec.add_assoc] <;> rfl

theorem retireJump {i : Index} {disp : BitVec 21} (which : Jump i disp) {s : Machine} {base : Address}
    (pc : s.regs.get? .PC = some (sitePC base i))
    (even : Sail.BitVec.access (sitePC base 21) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s)) :
    (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s =
      .ok true (put (put (staged base i s) .nextPC (sitePC base 21)) .PC (sitePC base 21)) := by
  let a := staged base i s
  let next := sequentialTarget base i
  have before : a.regs.get? .PC = some (sitePC base i) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans pc
  have nr : (get_next_pc ()).run a = .ok next a := run_read a .nextPC next (read_put _ _ _)
  have zeroWrite (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have effect : (execute_JAL disp (.Regidx 0)).run a =
      .ok (.Retire_Success ()) (put a .nextPC (sitePC base 21)) := by
    simp only [execute_JAL, run_bind, run_pure, nr, run_read a .PC _ before,
      jumpTarget which, permit_jump a _ even compressed, zeroWrite]
  have scalar : executeScalar (siteAt i).scalar = execute_JAL disp (.Regidx 0) := by
    cases which <;> rfl
  exact retire_site (siteMember i) _ _ pc (scalar.symm ▸ effect) (read_put _ .nextPC _)

theorem retireReturn {s : Machine} {base target : Address}
    (pc : s.regs.get? .PC = some (sitePC base 23)) (link : s.regs.get? .x1 = some target)
    (even : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base 23 s) = .ok true (staged base 23 s))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (staged base 23 s) = .ok false (staged base 23 s)) :
    (retireDecoded (siteAt 23).encoding.width (siteAt 23).instr).run s =
      .ok true (put (put (staged base 23 s) .nextPC target) .PC target) := by
  have source : (staged base 23 s).regs.get? .x1 = some target :=
    (read_put_other s .nextPC .x1 _ (by decide)).trans link
  have effect := run_link_return (staged base 23 s) target (sequentialTarget base 23)
    source (read_put _ _ _) even compressed landing
  have scalar : executeScalar (siteAt 23).scalar = execute_JALR 0 (.Regidx 1) (.Regidx 0) := by
    rfl
  exact retire_site (siteMember 23) _ _ pc (scalar.symm ▸ effect) (read_put _ .nextPC _)

private theorem executeCall (s : Machine) (pc link : BitVec 64) (offset : BitVec 21)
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

theorem CodeAt.call {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping}
    {base : Address} {s : Machine} (code : CodeAt mapping base 20 s)
    (even : Sail.BitVec.access (callee base) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base 20 s) =
      .ok true (staged base 20 s)) :
    Fetched base 20 s
      (put (put (put (staged base 20 s) .nextPC (callee base)) .x1
        (sequentialTarget base 20)) .PC (callee base)) := by
  have stagedPC : (staged base 20 s).regs.get? .PC = some (sitePC base 20) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans code.pc
  have destination : sitePC base 20 + (-180 : BitVec 21).signExtend 64 = callee base :=
    call_target base
  have aligned : Sail.BitVec.access (sitePC base 20 + (-180 : BitVec 21).signExtend 64) 0 = 0#1 := by
    rw [destination]
    exact even
  have effect := executeCall (staged base 20 s) (sitePC base 20) (sequentialTarget base 20)
    (-180) stagedPC (read_put _ _ _) aligned compressed
  rw [destination] at effect
  have next : (put (put (staged base 20 s) .nextPC (callee base)) .x1
      (sequentialTarget base 20)).regs.get? .nextPC = some (callee base) :=
    (read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _)
  exact fetchAndRetire code.image code.baseEven code.compressed code.landing code.pc
    code.word code.lower code.higher effect next

end Libp2p.ByteComparison.RISCV64
