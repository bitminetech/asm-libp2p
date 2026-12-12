import Models.SeenDeliveredRISCV64
import Proofs.ShellSizeRISCV64RAM
import Proofs.TopicTidyRISCV64Steps
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellAddressRISCV64Control

namespace Libp2p.SeenDelivered.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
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

theorem field_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address} (src : regidx)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (reads : (rX_bits src).run s = .ok base s) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read src offset 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have source : (get_transformed_data_addr src offset (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem result_vmem_from_RAM {s : Machine} {address physical word : Address}
    (grant : Libp2p.VarintLength.RISCV64.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (known : (rX_bits (.Regidx 12)).run s = .ok address s) :
    (vmem_write (.Regidx 12) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (Libp2p.VarintLength.RISCV64.patchWord s physical word) :=
  Libp2p.TopicTidy.RISCV64.wordStoreRAM word grant aligned known

end Libp2p.SeenDelivered.RISCV64
