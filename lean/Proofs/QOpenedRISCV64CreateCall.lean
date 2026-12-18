import Proofs.QOpenedReadSlot
import Proofs.StreamOpenRISCV64Child
import Proofs.StreamNewRISCV64Equal
import Proofs.QOpenedRISCV64Stages
noncomputable section
namespace Libp2p.QOpened.RISCV64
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

theorem slotRead (h : Machine) (e : Boundary c p s) (ok : decision c.q = .create) :
    loadWord p (createStream c p h c.q.create) (c.frame+48) = allocated c.q := by
  unfold createStream StreamNew.RISCV64.result
  apply readSlot (storeWord p) (loadWord p) (e.valid.create ok) c.state (c.frame+48) _
    (fun m => latest e m (stackWrite 48 (by decide) (by decide)))
  intro m x j al hj
  rw [(e.valid.inboundRequest ok).1] at hj
  apply preserved e (.inr (.inr ⟨j,⟨al,hj⟩,rfl⟩))
    (fun _ a => .inl (framePart e (i:=48) (by decide) a))
  exact fun _ a b => e.disjoint _ (statePart e hj b) (framePart e (i:=48) (by decide) a)

theorem setupDelta {a : StreamNew.RISCV64.Call} (en : StreamNew.RISCV64.Boundary a p t) :
    Delta p a.localMem.Contains t (StreamNew.RISCV64.setupMem a p t) := by
  apply StreamNew.RISCV64.Delta.set en _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : a.writable (a.frame+56)) (fun _ h => StreamNew.RISCV64.framePart en (i:=56) (by decide) h)
  apply StreamNew.RISCV64.Delta.set en _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : a.writable (a.frame+48)) (fun _ h => StreamNew.RISCV64.framePart en (i:=48) (by decide) h)
  apply StreamNew.RISCV64.Delta.set en _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : a.writable (a.frame+40)) (fun _ h => StreamNew.RISCV64.framePart en (i:=40) (by decide) h)
  exact StreamNew.RISCV64.spillChange en

theorem createLater (e : Boundary c p s) (ok : decision c.q = .create)
    {h : Machine} (f : Searched c p s h) (en : StreamNew.RISCV64.Boundary c.create p t)
    (mem : t.mem = (createMem c p h).mem) (fail : allocated c.q = 0) :
    Delta p c.later (saved c p s) (StreamNew.RISCV64.result c.create p t) := by
  have before : Delta p c.later (saved c p s) t :=
    (laterWrite e (laterWrite e (lookupChanges e f) 80 (by decide) (by decide) (by decide) c.q.wire)
       88 (by decide) (by decide) (by decide) 0).same mem
  have setup := before.chain (setupDelta en) (by
    intro x g
    left
    change (c.frame-80#64).toNat ≤ x.toNat ∧ x.toNat < (c.frame-80#64).toNat+80 at g
    change (c.frame-1280#64).toNat ≤ x.toNat ∧ x.toNat < (c.frame-1280#64).toNat+1280
    have bound : 1280 ≤ c.frame.toNat := by have := e.space; unfold Call.frame; bv_omega
    bv_omega)
  unfold StreamNew.RISCV64.result
  rw [StreamNew.reference,if_pos (show StreamNew.slot c.create.q = 0 from fail)]
  apply StreamNew.reserveKeeps (storeWord p) (Delta p c.later (saved c p s)) _ setup _ _ _ (e.valid.create ok)
  · exact fun nz => False.elim (nz fail)
  · exact fun nz => False.elim (nz fail)
  · intro m hm
    exact laterWrite e hm 48 (by decide) (by decide) (by decide) (allocated c.q)

theorem createCall (e : Boundary c p s) (ok : decision c.q = .create) {h : Machine} (f : Searched c p s h)
    (pre : Stable p s t) (args : createArgs c p h t) :
    ∃ v, Piece c p t v .create ∧ Live c p s v 62 ∧ v.regs.get? .x2 = some c.frame ∧
      v.mem = (StreamNew.RISCV64.result c.create p (createMem c p h)).mem ∧ Delta p c.rest (spills c p s) v ∧
      (allocated c.q = 0 → Delta p c.later (saved c p s) v) := by
  have en := e.createEntry ok h t f pre args
  obtain ⟨v,run,stable,pc,sp,_,mem⟩ := StreamNew.RISCV64.equal.effects _ _ _ en
  obtain ⟨w,rw,foot,_⟩ := StreamNew.RISCV64.equal.memorySafety _ _ _ en
  obtain ⟨_,_,_,det⟩ := StreamNew.RISCV64.equal.termination _ _ _ en
  cases (det _ run).trans (det _ rw).symm
  have frame : Stable p t v := ⟨stable.registers,stable.tags,stable.effects,stable.cycles,stable.choices,stable.ordinary⟩
  have start : Delta p c.rest (spills c p s) t :=
    (packet e (packet e (lookupRest e f) 80 (by decide) (by decide) (by decide) c.q.wire) 88 (by decide) (by decide) (by decide) 0).same args.2.2
  have delta : Delta p c.rest (spills c p s) v := by
    apply start.chain (Q:=c.create.owned) foot
    intro x hx
    rcases e.createSpace _ hx with a|a
    · exact .inr a
    · exact .inl (tailPart (i:=48) (by decide) (by decide) (frameBytes e 48 (by decide) a))
  have out : v.mem = (StreamNew.RISCV64.result c.create p t).mem := mem
  exact ⟨v,⟨en,run⟩,nextLive e (pre.trans frame) delta pc,sp,
    out.trans (StreamOpen.RISCV64.allocEq _ _ args.2.2),delta,fun fail => (createLater e ok f en args.2.2 fail).same out⟩

end Libp2p.QOpened.RISCV64
