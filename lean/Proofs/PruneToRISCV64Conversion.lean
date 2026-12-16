import Proofs.BackoffSecsRISCV64Equal
import Proofs.PruneToRISCV64Saved
namespace Libp2p.BackoffSecs.RISCV64.PruneCall
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
theorem return_pc {base stop : Address} {s t : Machine} {trace : List Observation}
    (run : FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

theorem deterministic {base stop : Address} {s t : Machine} {trace : List Observation}
    (a : FirstReturn base stop s trace t) {u : Machine} {other : List Observation}
    (b : FirstReturn base stop s other u) : u = t ∧ other = trace := by
  induction a generalizing u other with
  | done _ returned =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next _ notReturned => exact False.elim (notReturned returned)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases b with
    | done _ returned => exact False.elim (beforeReturn returned)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      obtain ⟨ret, obs⟩ := ih tail'
      refine ⟨ret, ?_⟩
      rw [obs]
      have offsetPC := Option.some.inj (pc.symm.trans ‹_ = some (base + BitVec.ofNat 64 alternate.offset)›)
      have sameWord := congrArg (fun x => x - base) offsetPC
      dsimp only at sameWord
      rw [BitVec.add_comm base, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at sameWord
      have sameOffset := congrArg BitVec.toNat sameWord
      have first := (site_bounds member).1
      have second := (site_bounds ‹alternate ∈ sites›).1
      have boundFirst : site.offset < 2 ^ 64 := by
        change site.offset + 4 ≤ 64 at first
        omega
      have boundSecond : alternate.offset < 2 ^ 64 := by
        change alternate.offset + 4 ≤ 64 at second
        omega
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt boundFirst, Nat.mod_eq_of_lt boundSecond] at sameOffset
      simp only [observe, sameOffset, sameEncoding]

end Libp2p.BackoffSecs.RISCV64.PruneCall
