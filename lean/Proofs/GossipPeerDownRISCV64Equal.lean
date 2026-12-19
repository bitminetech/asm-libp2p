import Proofs.GossipPeerDownRISCV64Complete
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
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




variable {cell topic count : Word} {row : Row} {plan : Plan}

theorem publicTrace : PublicTraceClaim := by
  intro p q c s t e g
  obtain ⟨plan,ok⟩ := uniform c
  obtain ⟨a,pre1,h1,m1⟩ := enter e
  obtain ⟨u1,run1,_⟩ := complete e ok pre1 h1 m1
  obtain ⟨b,pre2,h2,m2⟩ := enter g
  obtain ⟨u2,run2,_⟩ := complete g ok pre2 h2 m2
  rw [← publicDrop e g] at run2
  exact ⟨_,plan,u1,u2,run1,run2⟩

theorem verified (e : Boundary c p s) :
    ∃ xs plan u, Execution p c s xs plan u ∧
      Value p c s u ∧ ABI c p s u ∧ Unchanged c p s u ∧
      NestedAll c plan c.a.cell c.a.topic c.a.q.rows ∧ Bounded c xs plan ∧
      ∀ ys other v, Execution p c s ys other v → v = u := by
  obtain ⟨plan,ok⟩ := uniform c
  obtain ⟨a,pre,h,m⟩ := enter e
  exact ⟨_,plan,complete e ok pre h m⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    intro p c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,value⟩
  have abiClaim : ABIClaim := by
    intro p c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,abi⟩
  have memory : MemoryClaim := by
    intro p c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,safe,traffic c,nested⟩
  have term : TerminationClaim := by
    intro p c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,bound,uniq⟩
  have disclosure : DisclosureClaim := by
    intro p c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,value,safe⟩
  have effects : EffectsClaim := by
    intro p c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,abi,value⟩
  exact ⟨ref,abiClaim,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,PromiseDropPeer.RISCV64.equal.timing,MeshRemove.RISCV64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.GossipPeerDown.RISCV64
