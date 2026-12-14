import Proofs.KeepOutboundRISCV64Fetch
import Proofs.ListOutboundRISCV64
import Proofs.MplexHeaderRISCV64

namespace Libp2p.KeepOutbound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def lookupIndex : Fin 3 → Fin sites.length
  | 0 => ⟨29, by decide⟩
  | 1 => ⟨43, by decide⟩
  | 2 => ⟨53, by decide⟩

def lookupSite (i : Fin 3) : Site := sites[(lookupIndex i).val]

def lookupDisplacement (i : Fin 3) : BitVec 21 :=
  -(BitVec.ofNat 21 (1008 + (lookupSite i).offset))

theorem lookup_decodes (i : Fin 3) :
    (lookupSite i).instr = .JAL (lookupDisplacement i, .Regidx 1) ∧
    (lookupSite i).scalar = .JAL (lookupDisplacement i, .Regidx 1) ∧
    (lookupSite i).encoding.width = 4 ∧
    (lookupDisplacement i).signExtend 64 = -(BitVec.ofNat 64 (1008 + (lookupSite i).offset)) := by
  have lower : i.val < 3 := i.isLt
  have possibilities : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases possibilities with zero | one | two
  · have eq : i = 0 := Fin.ext zero
    subst i
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have eq : i = 1 := Fin.ext one
    subst i
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have eq : i = 2 := Fin.ext two
    subst i
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem linked_lookup_branch {base : Address} {mapping : LinuxMapping} {s : Machine}
    (i : Fin 3)
    (loaded : ImageMapped mapping base)
    (alignedBase : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 (lookupSite i).offset))
    (word : OrdinaryRead mapping s (base + BitVec.ofNat 64 (lookupSite i).offset) 4 (.InstructionFetch ()))
    (low : OrdinaryRead mapping s (base + BitVec.ofNat 64 (lookupSite i).offset) 2 (.InstructionFetch ()))
    (high : OrdinaryRead mapping s (base + BitVec.ofNat 64 (lookupSite i).offset + 2) 2 (.InstructionFetch ()))
    (alignedTarget : Sail.BitVec.access (outboundBase base) 0 = 0#1)
    (preparedCompressed : (currentlyEnabled .Ext_Zca).run
      (put s .nextPC (base + BitVec.ofNat 64 (lookupSite i).offset + 4)) =
      .ok true (put s .nextPC (base + BitVec.ofNat 64 (lookupSite i).offset + 4))) :
    ∃ t, (fetch ()).run s = .ok (fetchedEncoding (lookupSite i).encoding) s ∧
      (lookupSite i).encoding.decode.run s = .ok (lookupSite i).instr s ∧
      (retireDecoded (lookupSite i).encoding.width (lookupSite i).instr).run s = .ok true t ∧
      t.regs.get? .PC = some (outboundBase base) ∧
      t.regs.get? .x1 = some (base + BitVec.ofNat 64 (lookupSite i).offset + 4) ∧
      t.mem = s.mem := by
  let current := base + BitVec.ofNat 64 (lookupSite i).offset
  let resume := current + 4
  let prepared := put s .nextPC resume
  let updated := put (put prepared .nextPC (outboundBase base)) .x1 resume
  have member : lookupSite i ∈ sites := List.getElem_mem (lookupIndex i).isLt
  obtain ⟨_, scalar, width, displacement⟩ := lookup_decodes i
  have target : current + (lookupDisplacement i).signExtend 64 = outboundBase base := by
    rw [displacement, outboundBase, BitVec.sub_eq_add_neg, BitVec.ofNat_add]
    change base + BitVec.ofNat 64 (lookupSite i).offset +
      -(1008 + BitVec.ofNat 64 (lookupSite i).offset) = base + -1008
    bv_omega
  have before : prepared.regs.get? .PC = some current :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have effect := MplexHeader.RISCV64.execute_call prepared current resume (lookupDisplacement i)
    before (read_put _ _ _) (target.symm ▸ alignedTarget) preparedCompressed
  rw [target] at effect
  have scalarRun : (executeScalar (lookupSite i).scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 (lookupSite i).encoding.width)) =
      .ok (.Retire_Success ()) updated := by
    rw [width, scalar]
    exact effect
  have nextPC : updated.regs.get? .nextPC = some (outboundBase base) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  refine ⟨put updated .PC (outboundBase base), fetch_site loaded alignedBase compressed member atPC word low high,
    decoded_with_extensions s compressed landingPads member, retire_site member current _ atPC scalarRun nextPC,
    read_put _ _ _, ?_, rfl⟩
  exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Libp2p.KeepOutbound.RISCV64
