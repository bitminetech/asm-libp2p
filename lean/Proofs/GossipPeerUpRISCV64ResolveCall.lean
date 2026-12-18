import Proofs.StreamIndexRISCV64Equal
import Proofs.GossipPeerUpRISCV64Stages
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)


theorem resolveCall (e : Boundary c p s) (nz : opened c.q ≠ 0)
    (prev : Delta p c.rest (spills c p s) (resolveMem c p s))
    (value : loadWord p (resolveMem c p s) (c.frame+88) = opened c.q)
    (h : Stable p s t) (args : resolveArgs c p s t) :
    ∃ u, Piece c p t u .resolve ∧ Live c p s u 57 ∧ u.mem = (resolved c p s).mem ∧
      Delta p c.rest (spills c p s) u ∧ u.regs.get? .x2 = some c.frame := by
  have entry := e.resolveEntry nz t h args
  have mem := args.2.2
  have output : c.resolve.result p t = indexOf c.q := by
    change word (StreamIndex.slotIndex (loadWord p t (c.state+1312)).toNat
      (loadWord p t (c.frame+88)).toNat) = _
    rw [sameRead p mem,e.streamTable nz,value,indexBase e.valid]
    rfl
  obtain ⟨u,run,pc,det⟩ := StreamIndex.RISCV64.equal.termination _ _ _ entry
  obtain ⟨a,ar,_,regs⟩ := StreamIndex.RISCV64.equal.abi _ _ _ entry
  obtain ⟨b,br,_,ram,_⟩ := StreamIndex.RISCV64.equal.memorySafety _ _ _ entry
  obtain ⟨f,fr,tags,effects,cycles,choices⟩ := StreamIndex.RISCV64.equal.effects _ _ _ entry
  obtain ⟨v,vr,_,result,_⟩ := StreamIndex.RISCV64.equal.reference _ _ _ entry
  have ea := (det a _ ar).1
  have eb := (det b _ br).1
  have ef := (det f _ fr).1
  have ev := (det v _ vr).1
  subst a b f v
  have stable : Stable p t u := ⟨fun r hr => regs r (by cases r <;> first | rfl | contradiction),
    tags,effects,cycles,choices,ram⟩
  have eq : u.mem = (resolved c p s).mem := by
    unfold StreamIndex.RISCV64.referenceMemory at result
    rw [output] at result
    exact result.trans (storeEq mem (c.frame+96) (indexOf c.q) p)
  have rest := (packet e prev 96 (by decide) (by decide) (by decide) (indexOf c.q)).same eq
  exact ⟨u,⟨entry,run⟩,nextLive e (h.trans stable) rest pc,eq,rest,
    (regs .x2 rfl).trans args.1.2.2.1⟩

end Libp2p.GossipPeerUp.RISCV64
