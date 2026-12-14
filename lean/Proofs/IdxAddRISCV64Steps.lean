import Proofs.IdxAddRISCV64Decode
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellAddressRISCV64Control

namespace Libp2p.IdxAdd.RISCV64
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

theorem loadCell (s t : Machine) (word : BitVec 32)
    (read : (vmem_read (r 16) 0 4 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (write : (wX_bits (r 15) (word.setWidth 64)).run s = .ok () t) :
    (executeScalar (.LOAD (0, r 16, r 15, true, 4))).run s = .ok (.Retire_Success ()) t := by
  exact executeUnsignedLoad s t 0 (r 16) (r 15) 4 (Or.inr (Or.inl rfl)) word read write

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

end Libp2p.IdxAdd.RISCV64
