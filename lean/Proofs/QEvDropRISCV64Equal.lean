import Proofs.CopyRISCV64Equal
import Proofs.QEvDropRISCV64Access
import Proofs.QEvDropRISCV64Unique
import Proofs.QEvDropRISCV64Trace

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}


theorem terminates : TerminationClaim := by
  intro c p s e
  obtain ⟨xs,t,path,h,abi,_⟩ := execution e
  exact ⟨xs,t,⟨h,path.serial⟩,abi.1,path.serial.away e,fun _ _ other =>
    other.2.unique e path.serial (other.1.length.trans h.length.symm),bound e h⟩

theorem equal : Equal requirements := by
  constructor
  · intro c p s e
    obtain ⟨xs,t,path,h,_,ref,_⟩ := execution e
    exact ⟨xs,t,⟨h,path.serial⟩,ref,retained_wellFormed _ _ e.valid⟩
  · intro c p s e
    obtain ⟨xs,t,path,h,abi,_⟩ := execution e
    exact ⟨xs,t,⟨h,path.serial⟩,abi⟩
  · intro c p s e
    obtain ⟨xs,t,path,h,_,ref,_⟩ := execution e
    exact ⟨xs,t,⟨h,path.serial⟩,allowed e h,ref⟩
  · exact terminates
  · intro c p s e slots size safe
    obtain ⟨xs,t,path,h,_,ref,_⟩ := execution e
    exact ⟨xs,t,⟨h,path.serial⟩,ref,path.schedule slots (by rw [h.length,size]) safe⟩
  · intro c d p q s t e f base queue input stack accepted widths
    obtain ⟨xs,u,left,h,_⟩ := execution e
    obtain ⟨ys,v,right,g,_⟩ := execution f
    exact ⟨xs,ys,u,v,⟨h,left.serial⟩,⟨g,right.serial⟩,
      public_shape h g base queue input stack accepted widths⟩
  · intro c p s e
    obtain ⟨xs,t,path,h,_,ref,stable,_⟩ := execution e
    exact ⟨xs,t,⟨h,path.serial⟩,ref,stable⟩
  · exact ⟨by decide +kernel,Copy.RISCV64.equal.timing.1,terminates⟩
  · intro c p s e
    obtain ⟨xs,t,path,h,_,_,stable,outside⟩ := execution e
    exact ⟨xs,t,⟨h,path.serial⟩,stable,outside⟩

#print axioms equal

end Libp2p.QEvDrop.RISCV64
