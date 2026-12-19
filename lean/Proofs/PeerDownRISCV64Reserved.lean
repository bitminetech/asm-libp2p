import Proofs.PeerDownRecord
import Proofs.ActionReserveRISCV64Equal
import Proofs.PeerDownRISCV64Work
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





theorem reservedFrame (e : Boundary c p s) (entry : ShellEvent.RISCV64.Boundary p t (c.base-79920) c.a.actions c.work (c.base+64) c.a.q.action)
    (mem : u.mem = (reserved c p t).mem) :
    Delta p c.a.actionBytes t u ∧
    (ShellEvent.Fits c.a.q.action → loadWord p u (c.a.actions+16) =
      word (ShellEvent.newCount c.a.q.action)) := by
  constructor
  · apply Delta.same _ mem
    apply ShellEvent.append_invariant (P:=Delta p c.a.actionBytes t) (Delta.refl _ _ _)
    intro m x v d room loc
    intro y hy
    refine (ShellPollSet.RISCV64.patchWord_outside m (p.physical x) v y ?_).trans (d _ hy)
    intro j hj eq
    exact hy _ (targetWithin e.geometry.action room loc _ ⟨j,hj,rfl⟩)
      (eq.trans (entry.contiguous room x loc j hj).symm)
  · intro room
    rw [sameRead p mem]
    apply appendCount (put:=storeWord p) (read:=loadWord p) t e.geometry room
    · exact fun n v => mapped_saved_word p n _ v (entry.contiguous room _ .count)
    · intro n x v loc sep
      apply mapped_outside_word
      intro i hi j hj eq
      rw [← entry.contiguous room _ loc j hj] at eq
      have left := targetWithin e.geometry.action room .count _ ⟨i,hi,rfl⟩
      have right := targetWithin e.geometry.action room loc _ ⟨j,hj,rfl⟩
      have same := e.injective _ _ (.inr (.inr (.inl left))) (.inr (.inr (.inl right))) eq
      exact sep _ ⟨i,hi,rfl⟩ ⟨j,hj,same⟩

theorem actionSlots (e : Boundary c p s) (h : Delta p c.a.actionBytes t u)
    (slots : Slots c p t) : Slots c p u := by
  have keep (x : Word) (w : c.localWord x) : loadWord p u x = loadWord p t x := by
    apply Delta.read e h (fun _ h => .inr (.inr (.inl h))) (canRead (.inl w))
    rintro _ ⟨j,hj,rfl⟩
    exact (e.independent _ (.inl (e.inFrame _ w j hj))).2.2
  exact ⟨(keep (c.frame+88) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))).trans slots.link,
    (keep (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).trans slots.state,
    (keep (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).trans slots.request,
    (keep (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).trans slots.actions,
    (keep (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))).trans slots.peer⟩

end Libp2p.PeerDown.RISCV64
