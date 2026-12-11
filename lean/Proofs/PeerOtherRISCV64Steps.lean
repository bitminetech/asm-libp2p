import Proofs.PeerOtherRISCV64Decode
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellAddressRISCV64Control

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.ShellAddress.RISCV64 (execBranch executeUnsignedLoad)

private abbrev r : BitVec 5 → regidx := .Regidx

theorem load64 (s t : Machine) (off : BitVec 12) (src dst : regidx) (word : BitVec 64)
    (read : (vmem_read src (sign_extend (m := 64) off) 8 (.Load .Data) false false false).run s =
      .ok (.Ok word) s)
    (write : (wX_bits dst word).run s = .ok () t) :
    (executeScalar (.LOAD (off, src, dst, false, 8))).run s = .ok (.Retire_Success ()) t := by
  have same : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  exact executeUnsignedLoad s t off src dst 8 (Or.inr (Or.inr rfl)) word read
    (by simpa only [show ((8 : Nat) != 8) = false by rfl, same] using write)

theorem loadPhase (s t : Machine) (word : BitVec 32)
    (read : (vmem_read (r 5) 4 4 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (write : (wX_bits (r 6) (word.setWidth 64)).run s = .ok () t) :
    (executeScalar (.LOAD (4, r 5, r 6, true, 4))).run s = .ok (.Retire_Success ()) t := by
  exact executeUnsignedLoad s t 4 (r 5) (r 6) 4 (Or.inr (Or.inl rfl)) word read write

theorem addRecordAddress (s t : Machine) (state cursor : BitVec 64)
    (stateReg : (rX_bits (r 10)).run s = .ok state s)
    (cursorReg : (rX_bits (r 13)).run s = .ok cursor s)
    (write : (wX_bits (r 5) (state + cursor)).run s = .ok () t) :
    (executeScalar (.RTYPE (r 13, r 10, r 5, .ADD))).run s = .ok (.Retire_Success ()) t :=
  ShellSize.RISCV64.execute_add s (r 10) (r 13) (r 5) state cursor t stateReg cursorReg write

theorem advanceRecord (s t : Machine) (cursor : BitVec 64)
    (read : (rX_bits (r 13)).run s = .ok cursor s)
    (write : (wX_bits (r 13) (cursor + 1680)).run s = .ok () t) :
    (executeScalar (.ITYPE (1680, r 13, r 13, .ADDI))).run s = .ok (.Retire_Success ()) t :=
  ShellSize.RISCV64.execute_addi s t (r 13) (r 13) 1680 cursor read write

theorem subtractRemaining (s t : Machine) (remaining : BitVec 64)
    (read : (rX_bits (r 14)).run s = .ok remaining s)
    (write : (wX_bits (r 14) (remaining - 1)).run s = .ok () t) :
    (executeScalar (.ITYPE (-1, r 14, r 14, .ADDI))).run s = .ok (.Retire_Success ()) t := by
  have changeImm : (sign_extend (m := 64) (-1#12)) = -1#64 := by decide +kernel
  apply ShellSize.RISCV64.execute_addi s t (r 14) (r 14) (-1) remaining read
  change (wX_bits (r 14) (remaining + sign_extend (m := 64) (-1#12))).run s = _
  rw [changeImm, ← BitVec.sub_eq_add_neg]
  exact write

theorem constant (s t : Machine) (dest : regidx) (imm : BitVec 12)
    (write : (wX_bits dest (sign_extend (m := 64) imm)).run s = .ok () t) :
    (executeScalar (.ITYPE (imm, r 0, dest, .ADDI))).run s = .ok (.Retire_Success ()) t := by
  apply ShellSize.RISCV64.execute_addi s t (r 0) dest imm 0 (by rfl)
  change (wX_bits dest (0#64 + sign_extend (m := 64) imm)).run s = _
  rwa [BitVec.zero_add]

theorem branch (s : Machine) (left right : regidx) (equal : Bool) (x y pc target : BitVec 64)
    (off : BitVec 13) (atPC : s.regs.get? .PC = some pc)
    (knownLeft : (rX_bits left).run s = .ok x s) (knownRight : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) off = target)
    (even : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (.BTYPE (off, right, left, if equal then .BEQ else .BNE))).run s =
      .ok (.Retire_Success ()) (if ((x == y) == equal) then put s .nextPC target else s) :=
  execBranch s left right equal x y pc target off atPC knownLeft knownRight destination even compressed

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem storeResult (s t : Machine) (word : BitVec 64)
    (known : (rX_bits (r 13)).run s = .ok word s)
    (write : (vmem_write (r 12) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) t) :
    (executeScalar (.STORE (0, r 13, r 12, 8))).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  change (execute_STORE 0 (r 13) (r 12) 8).run s = _
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low, write]
  rfl

end Libp2p.PeerOther.RISCV64
