import Models.BehaviourPenaltyRISCV64Scalar

noncomputable section

set_option maxRecDepth 4096

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

def successorOffsets (site : Site) : List Nat :=
  let fall := site.offset + site.encoding.width
  match site.scalar with
  | .BTYPE (imm, _, _, _) => [(Int.ofNat site.offset + imm.toInt).toNat, fall]
  | .JAL (imm, _) => [(Int.ofNat site.offset + imm.toInt).toNat]
  | .JALR _ => []
  | _ => [fall]

private def validSuccessors (site : Site) : Bool :=
  (successorOffsets site).all fun offset => scalarSites.any (fun target => target.offset == offset)

private theorem allValidSuccessors : scalarSites.all validSuccessors = true := by decide +kernel

theorem successor_link {site : Site} (member : site ∈ scalarSites)
    {target : Nat} (next : target ∈ successorOffsets site) :
    ∃ destination ∈ scalarSites, destination.offset = target := by
  have checked := List.all_eq_true.mp (List.all_eq_true.mp allValidSuccessors site member) target next
  simpa only [List.any_eq_true, beq_iff_eq] using checked

private def branchAddressCheck (site : Site) : Bool :=
  let base := BitVec.ofNat 64 site.offset
  match site.scalar with
  | .BTYPE (imm, _, _, _) =>
      (base + sign_extend (m := 64) imm) ==
        BitVec.ofNat 64 (Int.ofNat site.offset + imm.toInt).toNat
  | .JAL (imm, _) =>
      (base + sign_extend (m := 64) imm) ==
        BitVec.ofNat 64 (Int.ofNat site.offset + imm.toInt).toNat
  | _ => true

private theorem allBranchAddresses : scalarSites.all branchAddressCheck = true := by decide +kernel

theorem branch_address {site : Site} (member : site ∈ scalarSites) (base : BitVec 64)
    (imm : BitVec 13) (rhs lhs : regidx) (op : bop)
    (kind : site.scalar = .BTYPE (imm, rhs, lhs, op)) :
    (base + BitVec.ofNat 64 site.offset) + sign_extend (m := 64) imm =
      base + BitVec.ofNat 64 (Int.ofNat site.offset + imm.toInt).toNat := by
  have checked := List.all_eq_true.mp allBranchAddresses site member
  rw [branchAddressCheck, kind] at checked
  rw [BitVec.add_assoc, beq_iff_eq.mp checked]

theorem jump_address {site : Site} (member : site ∈ scalarSites) (base : BitVec 64)
    (imm : BitVec 21) (dst : regidx)
    (kind : site.scalar = .JAL (imm, dst)) :
    (base + BitVec.ofNat 64 site.offset) + sign_extend (m := 64) imm =
      base + BitVec.ofNat 64 (Int.ofNat site.offset + imm.toInt).toNat := by
  have checked := List.all_eq_true.mp allBranchAddresses site member
  rw [branchAddressCheck, kind] at checked
  rw [BitVec.add_assoc, beq_iff_eq.mp checked]

end Libp2p.BehaviourPenalty.RISCV64
