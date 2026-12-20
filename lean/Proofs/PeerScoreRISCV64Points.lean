import Models.PeerScoreRISCV64Calls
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


inductive Point where
  | home (site : Site)
  | index (site : PeerIdx.RISCV64.Site)
  | parameters (site : Params.RISCV64.Site)
  | pair (site : PeerTopicAt.RISCV64.Site)
  | ip (site : IpCount.RISCV64.Site)

def Point.offset : Point → Word
  | .home i => (0 : Word) + word i.offset
  | .index i => (-20768 : Word) + word i.offset
  | .parameters i => (-464 : Word) + word i.offset
  | .pair i => (-20640 : Word) + word i.offset
  | .ip i => (672 : Word) + word i.offset

def points : List Point :=
  sites.map Point.home ++
  PeerIdx.RISCV64.sites.map Point.index ++
  Params.RISCV64.sites.map Point.parameters ++
  PeerTopicAt.RISCV64.sites.map Point.pair ++
  IpCount.RISCV64.sites.map Point.ip

private theorem distinct : (points.map Point.offset).Nodup := by decide +kernel

private theorem uniqueAt {xs : List Point} (h : (xs.map Point.offset).Nodup) {x y : Point}
    (a : x ∈ xs) (b : y ∈ xs) (e : x.offset = y.offset) : x = y := by
  induction xs with
  | nil => cases a
  | cons z zs ih =>
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp a with rfl | ax <;> rcases List.mem_cons.mp b with rfl | b
    · rfl
    · exact False.elim (apart (List.mem_map.mpr ⟨_,b,e.symm⟩))
    · exact False.elim (apart (List.mem_map.mpr ⟨_,ax,e⟩))
    · exact ih tail ax b

theorem Point.unique {x y : Point} (a : x ∈ points) (b : y ∈ points)
    (pc : some (c.base + x.offset) = some (c.base + y.offset)) : x = y := by
  apply uniqueAt distinct a b
  have e := congrArg (fun k => k-c.base) (Option.some.inj pc)
  dsimp only at e
  rwa [BitVec.add_comm c.base,BitVec.add_sub_cancel,BitVec.add_comm c.base,BitVec.add_sub_cancel] at e


end Libp2p.PeerScore.RISCV64
