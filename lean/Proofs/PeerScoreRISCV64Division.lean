import Proofs.PeerScoreRISCV64Scratch
import Proofs.PeerScoreRISCV64Fields
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


theorem divide (m t : Machine) (left right dest : regidx) (x y : Word) (nz : y ≠ 0)
    (l : (rX_bits left).run m = .ok x m)
    (r : (rX_bits right).run m = .ok y m)
    (h : (wX_bits dest (x / y)).run m = .ok () t) :
    (execute_DIV right left dest true).run m = .ok (.Retire_Success ()) t := by
  have test : (Sail.BitVec.toNatInt y == 0) = false := by
    have hn : y.toNat ≠ 0 := fun hx => nz (BitVec.eq_of_toNat_eq hx)
    simp [Sail.BitVec.toNatInt,hn]
  have raw : to_bits_truncate (l:=64) (Int.tdiv (Sail.BitVec.toNatInt x) (Sail.BitVec.toNatInt y)) =
      x / y := by
    change (BitVec.ofInt 65 (↑(x.toNat / y.toNat))).extractLsb' 0 64 = _
    apply BitVec.eq_of_toNat_eq
    have small := Nat.lt_of_le_of_lt (Nat.div_le_self x.toNat y.toNat) x.isLt
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofInt,BitVec.toNat_udiv]
    change _ = x.toNat / y.toNat
    generalize x.toNat / y.toNat = n at small ⊢
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact Nat.mod_eq_of_lt small
  simp only [execute_DIV,run_bind,l,r,if_true,show LeanRV64D.Functions.not true = false by rfl,
    Bool.false_and,Bool.false_eq_true,if_false,test,raw,h,RETIRE_SUCCESS]
  rfl

theorem Live.wordLoad {i j : Fin 166} (l : Live c p s t i) (e : Boundary c p s) (f : File)
    {ptr a x : Word} (src dst : regidx) (imm : BitVec 12) (reg : Register)
    (castWord : Word → RegisterType reg) (arg : Operand c p t a x)
    (shape : (siteAt i).scalar = .LOAD (imm,src,dst,false,8))
    (effective : ptr + sign_extend (m := 64) imm = a)
    (pointer : (rX_bits src).run (prepared c.base i t) = .ok ptr (prepared c.base i t))
    (write : ∀ m w, (wX_bits dst w).run m = .ok () (put m reg (castWord w)))
    (changed : volatile reg = true) (other : .nextPC ≠ reg) (pc : reg ≠ .PC)
    (ev : observe c.base (siteAt i) t = event c.base i (some (a,8)))
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    ∃ u, Segment c.base c.caller t f [event c.base i (some (a,8))] u f ∧ Live c p s u j ∧
      Changed t u reg ∧ u.regs.get? reg = some (castWord x) := by
  obtain ⟨edge,live⟩ := l.load e src dst imm reg castWord shape arg.allowed arg.aligned effective
    pointer arg.value write changed other seq
  refine ⟨_,?_,live,⟨rfl,fun r hr ne => advance_other _ _ _ _ _ _ hr.1 hr.2.1 ne⟩,
    advance_known _ _ _ _ _ pc⟩
  rw [← ev]
  exact edge f (.done _ _)

end Libp2p.PeerScore.RISCV64
