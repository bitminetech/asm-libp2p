import Proofs.PeerScoreRISCV64Chain
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



variable {g : File} {xs : List Observation}

theorem Path.chain (lib : Linked c p s) (a : Path c t f xs u g) : Chain c t f xs u g := by
  induction a with
  | append _ _ ha hb => exact ha.append hb
  | localSteps run =>
    induction run with
    | done => exact .done _ _
    | next site pre mem pc _ _ ran _ ih =>
      have member : Point.home site ∈ points := by
        simp only [points,List.mem_append]
        exact (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem mem)))))
      refine .next (.home site) member pre ?_ ran ih
      rw [Point.offset, show (0 : Word) + word site.offset = word site.offset from BitVec.zero_add _]
      exact pc
  | index run =>
    induction run with
    | done => exact .done _ _
    | next site pre mem pc _ _ ran _ ih =>
      have member : Point.index site ∈ points := by
        simp only [points,List.mem_append]
        exact (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem mem)))))
      have span : ∀ x ∈ PeerIdx.RISCV64.sites, x.offset < PeerIdx.RISCV64.executableExtent := by decide +kernel
      have before := lib.index.outside site.offset (span site mem)
      refine .next (.index site) member (fun e => before (Option.some.inj (pc.symm.trans e))) ?_ ⟨rfl,ran⟩ ih
      simpa only [Point.offset,Call.peerIndex,BitVec.sub_eq_add_neg,BitVec.add_assoc] using pc
  | parameters run =>
    induction run with
    | done => exact .done _ _
    | next site pre mem pc _ _ ran _ ih =>
      have member : Point.parameters site ∈ points := by
        simp only [points,List.mem_append]
        exact (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem mem))))
      have span : ∀ x ∈ Params.RISCV64.sites, x.offset < Params.RISCV64.executableExtent := by decide +kernel
      have before := lib.parameters.outside site.offset (span site mem)
      refine .next (.parameters site) member (fun e => before (Option.some.inj (pc.symm.trans e))) ?_ ⟨rfl,ran⟩ ih
      simpa only [Point.offset,Call.params,BitVec.sub_eq_add_neg,BitVec.add_assoc] using pc
  | pair run =>
    induction run with
    | done => exact .done _ _
    | next site pre mem pc _ _ ran _ ih =>
      have member : Point.pair site ∈ points := by
        simp only [points,List.mem_append]
        exact (Or.inl (Or.inr (List.mem_map_of_mem mem)))
      have span : ∀ x ∈ PeerTopicAt.RISCV64.sites, x.offset < PeerTopicAt.RISCV64.executableExtent := by decide +kernel
      have before := lib.pair.outside site.offset (span site mem)
      refine .next (.pair site) member (fun e => before (Option.some.inj (pc.symm.trans e))) ?_ ⟨rfl,ran⟩ ih
      simpa only [Point.offset,Call.cell,BitVec.sub_eq_add_neg,BitVec.add_assoc] using pc
  | ip run =>
    induction run with
    | done => exact .done _ _
    | next site pre mem pc _ _ ran _ ih =>
      have member : Point.ip site ∈ points := by
        simp only [points,List.mem_append]
        exact (Or.inr (List.mem_map_of_mem mem))
      have span : ∀ x ∈ IpCount.RISCV64.sites, x.offset < IpCount.RISCV64.executableExtent := by decide +kernel
      have before := lib.ip.outside site.offset (span site mem)
      refine .next (.ip site) member (fun e => before (Option.some.inj (pc.symm.trans e))) ?_ ⟨rfl,ran⟩ ih
      simpa only [Point.offset,Call.count,BitVec.sub_eq_add_neg,BitVec.add_assoc] using pc

end Libp2p.PeerScore.RISCV64
