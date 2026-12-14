import Proofs.KeepOutboundRISCV64Loop
import Proofs.KeepOutboundRISCV64Identity
import Requirements.KeepOutboundRISCV64Equal

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


theorem Post.abi (h : Post c p s t saved) : ABI c p s t saved :=
  ⟨h.stable,h.pc,h.stack,h.zero,h.regs⟩

theorem Post.result (h : Post c p s t saved) : Result c p t :=
  ⟨h.zero,h.mem.contents,h.mem.perm⟩

theorem termination : TerminationClaim := by
  intro c p s saved e
  obtain ⟨tr,bound,all⟩ := serial c
  obtain ⟨t,path,_,h⟩ := all p s saved e
  have r := path.run h.pc
  exact ⟨tr,t,r,h.pc,bound,fun _ _ other => other.unique r⟩

theorem equal : Equal requirements where
  reference := by
    intro c p s saved e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,path,_,h⟩ := all p s saved e
    exact ⟨tr,t,path.run h.pc,h.result⟩
  abi := by
    intro c p s saved e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,path,_,h⟩ := all p s saved e
    exact ⟨tr,t,path.run h.pc,h.abi⟩
  memorySafety := by
    intro c p s saved e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,path,safe,h⟩ := all p s saved e
    exact ⟨tr,t,path.run h.pc,h.stable.2,h.mem.outside,safe⟩
  termination := termination
  concurrency := by
    intro c p s saved e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,path,_,h⟩ := all p s saved e
    exact ⟨tr,t,path.run h.pc,h.abi,h.result,fun groups length safe =>
      path.schedule h.pc [] groups length (by simp) safe⟩
  publicTrace := by
    intro c
    obtain ⟨tr,_,all⟩ := serial c
    refine ⟨tr,?_⟩
    intro p s saved e
    obtain ⟨t,path,_,h⟩ := all p s saved e
    exact ⟨t,path.run h.pc⟩
  disclosure := by
    intro c p s saved e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,path,_,h⟩ := all p s saved e
    exact ⟨tr,t,path.run h.pc,h.result,h.abi,h.mem.outside⟩
  timing := ⟨rfl,rfl,termination⟩
  effects := by
    intro c p s saved e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,path,_,h⟩ := all p s saved e
    exact ⟨tr,t,path.run h.pc,h.stable⟩

end Libp2p.KeepOutbound.RISCV64
