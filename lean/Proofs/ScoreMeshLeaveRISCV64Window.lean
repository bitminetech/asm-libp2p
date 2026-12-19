import Proofs.ScoreMeshLeaveRISCV64Branch
import Proofs.ScoreMeshLeaveRISCV64Add
import Proofs.BehaviourPenaltyRISCV64Refine

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open BehaviourPenalty.RISCV64 (ScalarState RegisterView physicalReg projectReg
  ArithmeticEffect scalarStep branchTaken replaceReg read_replace_next_pc
  execute_branch execute_unlinked_jump)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

def scratch : regidx → Bool
  | .Regidx k =>
    let r := (physicalReg k.toNat).1
    k != 0#5 && volatile r && r != .x1 && r != .x2 && r != .x10 && r != .x31 &&
      r != .mstatus && r != .fcsr

def targetOk {n : Nat} (off : Nat) (imm : BitVec n) : Bool :=
  let target := (Int.ofNat off + imm.toInt).toNat
  word off + sign_extend (m := 64) imm == word target && target % 2 == 0

def supported (off : Nat) : instruction → Bool
  | .RTYPE (_,_,dst,_) => scratch dst
  | .ITYPE (_,_,dst,_) => scratch dst
  | .SHIFTIOP (_,_,dst,_) => scratch dst
  | .BTYPE (imm,_,_,_) => targetOk off imm
  | .JAL (imm,.Regidx k) => (k == 0#5) && targetOk off imm
  | _ => false

theorem layout (i : Fin 159) : (siteAt i).offset = i.val*4 := by
  have offsets : ∀ k : Fin 159, (siteAt k).offset = k.val * 4 := by decide +kernel
  exact offsets i

theorem accepted (i : Fin 159) (h : 40 ≤ i.val ∧ i.val < 137) :
    supported (siteAt i).offset (siteAt i).scalar = true := by
  have all : ∀ k : Fin 159, 40 ≤ k.val ∧ k.val < 137 →
      supported (siteAt k).offset (siteAt k).scalar = true := by decide +kernel
  exact all i h

theorem classify (op : instruction) (off : Nat) (good : supported off op = true) (v : ScalarState) :
    (∃ dst result, ArithmeticEffect v op dst result ∧ scratch dst = true) ∨
    (∃ imm a b k, op = .BTYPE (imm,a,b,k) ∧ targetOk off imm = true) ∨
    (∃ imm, op = .JAL (imm,zreg) ∧ targetOk off imm = true) := by
  unfold supported at good
  split at good
  · exact .inl ⟨_,_,.registers _ _ _ _,good⟩
  · exact .inl ⟨_,_,.immediate _ _ _ _,good⟩
  · exact .inl ⟨_,_,.shift _ _ _ _,good⟩
  · exact .inr (.inl ⟨_,_,_,_,rfl,good⟩)
  · simp only [Bool.and_eq_true,beq_iff_eq] at good
    obtain ⟨eq,yes⟩ := good
    rw [eq]
    exact .inr (.inr ⟨_,rfl,yes⟩)
  · contradiction

structure Preserved (t u : Machine) : Prop where
  mem : u.mem = t.mem
  reg : ∀ r, (r = .x1 ∨ r = .x2 ∨ r = .x10 ∨ r = .x31 ∨ r = .mstatus ∨ r = .fcsr) →
    u.regs.get? r = t.regs.get? r

theorem Preserved.refl (t : Machine) : Preserved t t := ⟨rfl,fun _ _ => rfl⟩
theorem Preserved.trans {v : Machine} (a : Preserved t u) (b : Preserved u v) : Preserved t v :=
  ⟨b.mem.trans a.mem,fun r hr => (b.reg r hr).trans (a.reg r hr)⟩

theorem Preserved.pc (t : Machine) (a : Address) : Preserved t (put t .PC a) :=
  ⟨rfl,fun r hr => read_put_other _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)⟩

theorem Preserved.next (t : Machine) (a : Address) : Preserved t (put t .nextPC a) :=
  ⟨rfl,fun r hr => read_put_other _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)⟩

theorem replaceSafe (stable : Stable p s t) (dst : regidx) (w : Word) (ok : scratch dst = true) :
    Stable p s (replaceReg t w dst) ∧ Preserved t (replaceReg t w dst) := by
  cases dst with
  | Regidx k =>
    simp only [scratch,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨nz,changeable⟩,one⟩,two⟩,ten⟩,last⟩,ms⟩,fc⟩ := ok
    simp only [replaceReg,if_neg nz]
    refine ⟨stable.put _ _ changeable,rfl,?_⟩
    intro r hr
    apply read_put_other
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Ne.symm (by assumption)

end Libp2p.ScoreMeshLeave.RISCV64
