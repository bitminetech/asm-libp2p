import Proofs.VarintLengthRISCV64Fetch
import Proofs.Discv5IPLANRISCV64RAM

namespace Libp2p.VarintLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Ordinary Linux RAM grants produce the eight-byte Sail load through x10. -/
theorem input_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x10 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read (.Regidx 10#5) 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have reads : (rX_bits (.Regidx 10#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 address pointer]
  have source : (get_transformed_data_addr (.Regidx 10#5) 0#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      BitVec.add_zero, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

/-- The fetched input load reads the little-endian word from a Linux RAM loan. -/
theorem load_from_RAM {mapping : LinuxMapping} {s : Machine} {base address : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 0))
    (word : OrdinaryRead mapping s (sitePC base 0) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 0) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 0 + 2#64) 2 (.InstructionFetch ()))
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : (prepared base 0 s).regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (prepared base 0 s).regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run (prepared base 0 s) = .ok mode (prepared base 0 s))
    (ram : OrdinaryRead mapping (prepared base 0 s) address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : (prepared base 0 s).regs.get? .x10 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run (prepared base 0 s) =
      .ok (.Virtaddr address) (prepared base 0 s)) :
    Replay base s [observe base (siteAt 0) s]
      (writeAdvanced base 0 s .x5 (mappedBytes mapping address 8)) := by
  apply load_fetched (mappedBytes mapping address 8) image even profile atPC word lower higher
  exact input_vmem_from_RAM status mode atStatus mp user translateMode ram aligned pointer unmasked

end Libp2p.VarintLength.RISCV64
