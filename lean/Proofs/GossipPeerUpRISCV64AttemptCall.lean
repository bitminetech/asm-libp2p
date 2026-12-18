import Proofs.GossipPeerUpRISCV64AttemptMemory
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


theorem attemptCall (e : Boundary c p s) (prev : Delta p c.rest (spills c p s) (cleared c p s))
    (h : Stable p s t) (args : attemptArgs c p s t) :
    ∃ u, Piece c p t u .attempt ∧ Live c p s u 51 ∧ u.mem = (resolveMem c p s).mem ∧
      Delta p c.rest (spills c p s) (resolveMem c p s) ∧ u.regs.get? .x2 = some c.frame ∧
      loadWord p (resolveMem c p s) (c.frame+88) = opened c.q ∧ Correct c.q := by
  have en := e.attemptEntry t h args
  obtain ⟨u,run,⟨abi,pc,sp,_,_,mem,foot⟩,ok⟩ := StreamOpen.RISCV64.verified en
  have stable : Stable p t u := ⟨fun r hr => abi.registers r (by cases r <;> first | rfl | contradiction),
    abi.tags,abi.effects,abi.cycles,abi.choices,abi.ordinary⟩
  have eq : u.mem = (resolveMem c p s).mem :=
    Eq.trans mem (StreamOpen.RISCV64.sameResult en.valid p args.2.2)
  have d := packet e prev 48 (by decide) (by decide) (by decide) (conn c.q)
  have d := packet e d 56 (by decide) (by decide) (by decide) c.q.stream.target
  have d := packet e d 64 (by decide) (by decide) (by decide) c.q.stream.tag
  have d := packet e d 72 (by decide) (by decide) (by decide) c.q.stream.list
  have d := packet e d 80 (by decide) (by decide) (by decide) c.q.stream.count
  have before : Delta p c.rest (spills c p s) t := d.same args.2.2
  have after := before.chain (show Delta p c.attempt.owned t u from foot) e.attemptSpace
  refine ⟨u,⟨en,run⟩,nextLive e (h.trans stable) after pc,eq,after.same eq.symm,sp,?_,correct e.valid ok⟩
  obtain ⟨m,hm⟩ := StreamOpen.RISCV64.lastWrite c.attempt p (attemptMem c p s)
  unfold resolveMem
  rw [hm]
  exact latest e m (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88)) (opened c.q)

end Libp2p.GossipPeerUp.RISCV64
