import Proofs.PeerDownRISCV64Determined
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem verified (e : Boundary c p s) :
    ∃ xs plan d u, Execution p c s xs plan d u ∧ Value p c s d u ∧
      ABI c p s u ∧ Unchanged c p s u ∧ Nested p c plan d ∧
      Bounded p c xs plan d ∧
      ∀ ys other f v, Execution p c s ys other f v → v = u := by
  obtain ⟨a,leadRun,entered,mem⟩ := enter e
  have entry := gossipEntry e entered mem
  obtain ⟨xs,plan,b,run,post,abiG,sameG,nestedG,boundG,_⟩ := GossipPeerDown.RISCV64.verified entry
  obtain ⟨hb,spb,delta,slots⟩ := resume e entered mem abiG sameG
  obtain ⟨m,r,w,v,j,t,actionRun,actionEntry,actionValue,ht,spt,slotsT,dt⟩ :=
    notify e hb spb delta slots
  obtain ⟨l,k,y,z,u,closeRun,closeEntry,closeValue,abi,safe⟩ :=
    closePeer e ht spt dt slotsT
  let d : Checkpoints := ⟨a,b,m,r,w,v,j,t,l,k,y,z⟩
  have execution : Execution p c s xs plan d u := ⟨leadRun,run,actionRun,closeRun⟩
  have value : Value p c s d u :=
    ⟨mem,entered.ctl,post,actionValue,closeValue⟩
  have nested : Nested p c plan d := ⟨entry,nestedG,actionEntry,closeEntry⟩
  exact ⟨xs,plan,d,u,execution,value,abi,safe,nested,bounded e value nested boundG,
    fun _ _ _ _ other => determined e execution nested other⟩


end Libp2p.PeerDown.RISCV64
