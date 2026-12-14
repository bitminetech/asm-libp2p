import Proofs.PeerFindRISCV64Frame

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open VarintLength.RISCV64 (DecodeProfile patchByte patchWord)

private def resultValue {α ε : Type} : EStateM.Result ε Machine α → Option α
  | .ok value _ => some value
  | .error _ _ => none

private theorem readReg_value {s t : Machine} (same : s.regs = t.regs)
    (r : Register) (convert : RegisterType r → Address) :
    resultValue (((do let v ← LeanRV64D.readReg r; pure (convert v)) : SailM Address).run s) =
      resultValue (((do let v ← LeanRV64D.readReg r; pure (convert v)) : SailM Address).run t) := by
  unfold LeanRV64D.readReg PreSail.readReg
  simp only [run_bind]
  have getS : (get : SailM Machine).run s = .ok s s := rfl
  have getT : (get : SailM Machine).run t = .ok t t := rfl
  rw [getS, getT]
  simp only [same]
  cases t.regs.get? r <;> rfl

private theorem rX_value {s t : Machine} (same : s.regs = t.regs) (reg : regidx) :
    resultValue ((rX_bits reg).run s) = resultValue ((rX_bits reg).run t) := by
  cases reg with
  | Regidx idx =>
    change resultValue ((rX (.Regno (Sail.BitVec.toNatInt idx).toNat)).run s) =
      resultValue ((rX (.Regno (Sail.BitVec.toNatInt idx).toNat)).run t)
    generalize (Sail.BitVec.toNatInt idx).toNat = num
    unfold rX
    dsimp only
    split <;> first | rfl | exact readReg_value same _ _

theorem observation_peers (s : Machine) (base : Address) (i : Index) (peers : List Peer) :
    observation base i (applyPeers s peers) = observation base i s := by
  unfold observation dataAt
  split
  · rename_i offset reg _ _ width _
    have values := rX_value (applyPeers_regs s peers) reg
    cases resultA : (rX_bits reg).run (applyPeers s peers) <;>
      cases resultB : (rX_bits reg).run s <;>
      simp only [resultA, resultB, resultValue, reduceCtorEq, Option.some.injEq] at values ⊢ <;>
      first | contradiction | rfl | simp only [values]
  · rename_i _ _ reg _ _
    have values := rX_value (applyPeers_regs s peers) reg
    cases resultA : (rX_bits reg).run (applyPeers s peers) <;>
      cases resultB : (rX_bits reg).run s <;>
      simp only [resultA, resultB, resultValue, reduceCtorEq, Option.some.injEq] at values ⊢ <;>
      first | contradiction | rfl | simp only [values]
  · rfl

end Libp2p.PeerFind.RISCV64
