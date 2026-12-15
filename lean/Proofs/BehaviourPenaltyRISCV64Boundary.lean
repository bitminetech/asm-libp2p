import Requirements.BehaviourPenaltyRISCV64Execution
import Proofs.BehaviourPenaltyRISCV64Fetch
import Proofs.BehaviourPenaltyRISCV64Scalar
import Proofs.RISCV64FFlags
import Proofs.VarintLengthRISCV64RAM

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset virtualWordWrite patchWord)

theorem single {c : Call} {p : Placement} {initial s t : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial s)
    (member : site ∈ scalarSites) (rom : ImageMapped (p.view s) c.base)
    (pc : s.regs.get? .PC = some (addressAt c.base site.offset))
    (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t) :
    Single c site s t := by
  let profile := entry.profile s stable
  obtain ⟨⟨offset, encoding, i⟩, triple, rfl⟩ := List.mem_map.mp member
  have listed : (offset, encoding) ∈ layout := by
    rw [← exactLayout]
    exact List.mem_map.mpr ⟨_, triple, rfl⟩
  have bound := (site_bounds listed).1
  have upper : Span ⟨c.base, executableExtent⟩ (addressAt c.base offset + 2#64) 2 := by
    unfold addressAt
    rw [address_offset]
    exact code_span c.base entry.codeValid _ _ (by omega)
  refine ⟨pc, ?_, fetch_site rom entry.codeAligned profile.compressed listed pc
    (entry.fetch s stable _ _ (Or.inr rfl) (code_span c.base entry.codeValid _ _ bound)).ordinary
    (entry.fetch s stable _ _ (Or.inl rfl) (code_span c.base entry.codeValid _ _ (by omega))).ordinary
    (entry.fetch s stable _ _ (Or.inl rfl) upper).ordinary,
    decodeSites s profile.compressed profile.noLandingPads profile.csr _ triple,
    retired⟩
  rw [pc]
  exact fun same => entry.backOutside _ member (Option.some.inj same)

theorem load_grant {c : Call} {p : Placement} {initial s : Machine}
    (entry : Entry c p initial) (stable : Stable p initial s)
    {source : regidx} {address : Address} (buffer : address ∈ c.buffers)
    (pointer : (rX_bits source).run s = .ok address s) :
    (vmem_read source 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (p.view s) address 8)) s := by
  let profile := entry.profile s stable
  obtain ⟨status, mode, statusRead, mprv, translation⟩ := profile.data
  have unmasked := entry.readUnmasked s stable address buffer
  have sourceAddress : (get_transformed_data_addr source 0#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, pointer,
      BitVec.add_zero, unmasked]
  have data := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode statusRead mprv profile.user
    translation (entry.read s stable address buffer).ordinary (entry.argAligned address buffer)
  simp only [EStateM.run] at sourceAddress data
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, sourceAddress, data]

theorem store_grant {c : Call} {p : Placement} {initial s : Machine}
    (entry : Entry c p initial) (stable : Stable p initial s) (word : Word)
    (pointer : s.regs.get? .x10 = some c.counter) :
    (vmem_write (.Regidx 10#5) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s (p.physical c.counter) word) := by
  have read : (rX_bits (.Regidx 10#5)).run s = .ok c.counter s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 c.counter pointer]
  have ram := entry.write s stable
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram (entry.argAligned c.counter (by simp [Call.buffers])) word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

def nextAddress (c : Call) (site : Site) : Address :=
  addressAt c.base site.offset + BitVec.ofNat 64 site.encoding.width

def prepared (c : Call) (site : Site) (s : Machine) : Machine :=
  put s .nextPC (nextAddress c site)

theorem Stable.prepare {c : Call} {p : Placement} {initial s : Machine}
    (stable : Stable p initial s) (site : Site) : Stable p initial (prepared c site s) := by
  refine ⟨⟨?_, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩, stable.2, ?_⟩
  case refine_2 =>
    rw [prepared, read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact stable.control
  intro r keeps
  have different : r ≠ .nextPC := by
    intro same
    subst r
    contradiction
  rw [prepared, read_put_other _ _ _ _ different]
  exact stable.1.registers r keeps

theorem retire_store {c : Call} {p : Placement} {initial s : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial s)
    (member : site ∈ scalarSites) (rom : ImageMapped (p.view s) c.base)
    (pc : s.regs.get? .PC = some (addressAt c.base site.offset))
    (scalar : site.scalar = .STORE (0, .Regidx 13, .Regidx 10, 8))
    (pointer : s.regs.get? .x10 = some c.counter)
    (value : Word) (source : (rX_bits (.Regidx 13)).run (prepared c site s) = .ok value (prepared c site s)) :
    Single c site s (put (patchWord (prepared c site s) (p.physical c.counter) value)
      .PC (nextAddress c site)) := by
  let t := prepared c site s
  have address : t.regs.get? .x10 = some c.counter :=
    (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans pointer
  apply single entry stable member rom pc
  apply retire_site member _ _ pc
  · change (executeBase site.scalar).run t = _
    rw [scalar]
    exact execute_store t _ (.Regidx 13) (.Regidx 10) value source
      (store_grant entry (stable.prepare site) value address)
  · change t.regs.get? .nextPC = _
    exact read_put _ _ _

theorem retire_flags {c : Call} {p : Placement} {initial s : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial s)
    (member : site ∈ scalarSites) (rom : ImageMapped (p.view s) c.base)
    (pc : s.regs.get? .PC = some (addressAt c.base site.offset))
    (scalar : site.scalar = .CSRReg (1, .Regidx 12, zreg, .CSRRS))
    (raised : Word) (flags : (rX_bits (.Regidx 12)).run (prepared c site s) = .ok raised (prepared c site s)) :
    ∃ control status,
      s.regs.get? .fcsr = some control ∧ s.regs.get? .mstatus = some status ∧
      Single c site s (put (Libp2p.RISCV64.FFlags.withFflags (prepared c site s) control status
        (_get_Fcsr_FFLAGS control ||| raised.setWidth 5)) .PC (nextAddress c site)) := by
  let t := prepared c site s
  let profile := entry.profile t (stable.prepare site)
  obtain ⟨control, fcsr⟩ := profile.control
  obtain ⟨isa, status, misa, mstatus, float, enabled⟩ := profile.float
  have stableControl : t.regs.get? .fcsr = s.regs.get? .fcsr := read_put_other _ _ _ _ (by decide)
  have stableStatus : t.regs.get? .mstatus = s.regs.get? .mstatus := read_put_other _ _ _ _ (by decide)
  refine ⟨control, status, stableControl.symm.trans fcsr, stableStatus.symm.trans mstatus,
    single entry stable member rom pc ?_⟩
  apply retire_site member _ _ pc
  · change (executeBase site.scalar).run t = _
    rw [scalar]
    apply Libp2p.RISCV64.FFlags.setStickyFFlags t (.Regidx 12) raised (by decide) flags .User
      profile.user _ control status fcsr mstatus
    exact Libp2p.RISCV64.FFlags.allowUserFFlags t isa status misa mstatus float enabled profile.noZfinx
  · let updatedFRM := Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)
    let updatedFlags := Sail.BitVec.updateSubrange updatedFRM 4 0 (_get_Fcsr_FFLAGS control ||| raised.setWidth 5)
    let updatedFS := Sail.BitVec.updateSubrange status 14 13 3#2
    let updatedSD := Sail.BitVec.updateSubrange updatedFS 63 63 1#1
    change (put (put (put (put t .fcsr updatedFRM) .fcsr updatedFlags) .mstatus updatedFS)
      .mstatus updatedSD).regs.get? .nextPC = _
    have ms : Register.nextPC ≠ .mstatus := by decide
    have csr : Register.nextPC ≠ .fcsr := by decide
    simp only [read_put_other _ _ _ _ ms, read_put_other _ _ _ _ csr]
    exact read_put _ _ _

end Libp2p.BehaviourPenalty.RISCV64
