import Proofs.GossipPeerUpRISCV64AttemptMemory
import Proofs.OnOpenStreamRISCV64CopyCall
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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


variable {h m : Machine}

theorem attemptSub (e : Boundary c p s) (x : Address) (w : c.attempt.owned x) : c.rest x := by
  rcases e.attemptSpace x w with a|a
  · exact .inr a
  · exact .inl (tailPart (i:=112) (by decide) (by decide) (frameBytes e 112 (by decide) a))

theorem packReason (e : Boundary c p s) (why : loadWord p m (c.frame+40) = 4) :
    loadWord p (pack c p c.q.stream m) (c.frame+40) = 4 := by
  have p0 := why
  have p1 := (apartWord e m 40 72 (by decide) (by decide) (by decide) (by decide) (StreamOpen.conn c.q.stream)).trans p0
  have p2 := (apartWord e (storeWord p m (c.frame+72) (StreamOpen.conn c.q.stream)) 40 80 (by decide) (by decide) (by decide) (by decide) (c.q.stream.target)).trans p1
  have p3 := (apartWord e (storeWord p (storeWord p m (c.frame+72) (StreamOpen.conn c.q.stream)) (c.frame+80) (c.q.stream.target)) 40 88 (by decide) (by decide) (by decide) (by decide) (c.q.stream.tag)).trans p2
  have p4 := (apartWord e (storeWord p (storeWord p (storeWord p m (c.frame+72) (StreamOpen.conn c.q.stream)) (c.frame+80) (c.q.stream.target)) (c.frame+88) (c.q.stream.tag)) 40 96 (by decide) (by decide) (by decide) (by decide) (c.q.stream.list)).trans p3
  have p5 := (apartWord e (storeWord p (storeWord p (storeWord p (storeWord p m (c.frame+72) (StreamOpen.conn c.q.stream)) (c.frame+80) (c.q.stream.target)) (c.frame+88) (c.q.stream.tag)) (c.frame+96) (c.q.stream.list)) 40 104 (by decide) (by decide) (by decide) (by decide) (c.q.stream.count)).trans p4
  exact p5

theorem attemptCall (e : Boundary c p s) (sel : selected c.q) (f : Searched c p s h)
    (cm : Copied c p h m) (prev : Delta p c.rest (spills c p s) m)
    (why : loadWord p m (c.frame+40) = 4)
    (st : Stable p s t) (args : attemptArgs c p m t) :
    ∃ u, Piece c p t u .attempt ∧ Live c p s u 66 ∧ u.mem = (attempt c p m c.q.stream).mem ∧
      Delta p c.rest (spills c p s) (attempt c p m c.q.stream) ∧ u.regs.get? .x2 = some c.frame ∧
      loadWord p (attempt c p m c.q.stream) (c.frame+112) = opened c.q ∧ Correct c.q ∧
      loadWord p (attempt c p m c.q.stream) (c.frame+40) = 4 := by
  have en := e.attemptEntry sel h m t f cm st args
  obtain ⟨u,run,⟨abi,pc,sp,_,_,mem,foot⟩,ok⟩ := StreamOpen.RISCV64.verified en
  have stable : Stable p t u := ⟨fun r hr => abi.registers r (by cases r <;> first | rfl | contradiction),
    abi.tags,abi.effects,abi.cycles,abi.choices,abi.ordinary⟩
  have eq : u.mem = (attempt c p m c.q.stream).mem :=
    Eq.trans mem (StreamOpen.RISCV64.sameResult en.valid p args.2.2)
  have d := packet e prev 72 (by decide) (by decide) (by decide) (StreamOpen.conn c.q.stream)
  have d := packet e d 80 (by decide) (by decide) (by decide) (c.q.stream.target)
  have d := packet e d 88 (by decide) (by decide) (by decide) (c.q.stream.tag)
  have d := packet e d 96 (by decide) (by decide) (by decide) (c.q.stream.list)
  have d := packet e d 104 (by decide) (by decide) (by decide) (c.q.stream.count)
  have before : Delta p c.rest (spills c p s) t := d.same args.2.2
  have step : Delta p c.attempt.owned t u := foot
  have after := before.chain step (attemptSub e)
  refine ⟨u,⟨en,run⟩,nextLive e (st.trans stable) after pc,eq,after.same eq.symm,sp,?_,correct e.valid (fun _ => ok),?_⟩
  · obtain ⟨n,hn⟩ := StreamOpen.RISCV64.lastWrite c.attempt p (pack c p c.q.stream m)
    unfold attempt
    rw [hn]
    exact latest e n (.inl ⟨112,by decide,by decide,rfl⟩ : c.writable (c.frame+112)) (opened c.q)
  · rw [sameRead p eq.symm]
    refine Eq.trans ?_ ((congrFun (sameRead p args.2.2) _).trans (packReason e why))
    apply Delta.read e step (fun _ g => restOwned e _ (attemptSub e _ g))
      (fun _ a => .inl (framePart e (i:=40) (by decide) a))
    intro x hx w
    rcases e.attemptSpace x w with a|a
    · exact e.reserved _ (framePart e (i:=40) (by decide) hx) a
    · obtain ⟨⟨j,hj⟩,rfl⟩ := hx
      obtain ⟨⟨k,hk⟩,eq⟩ := frameBytes e 112 (by decide) a
      unfold word at eq; bv_omega

end Libp2p.OnOpenStream.RISCV64
