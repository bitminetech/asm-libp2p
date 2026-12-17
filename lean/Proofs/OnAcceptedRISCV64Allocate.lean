import Proofs.KeepOutboundRISCV64Boundary
import Proofs.ConnNewRISCV64Equal
import Proofs.OnAcceptedRISCV64View
import Proofs.OnAcceptedRISCV64Start
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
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

theorem sameAllocation (a : ConnNew.RISCV64.Call) (p : Mapping) (h : t.mem = u.mem) :
    (ConnNew.RISCV64.result a p t).mem = (ConnNew.RISCV64.result a p u).mem := by
  have hs : (ConnNew.RISCV64.setupMem a p t).mem = (ConnNew.RISCV64.setupMem a p u).mem := by
    unfold ConnNew.RISCV64.setupMem ConnNew.RISCV64.spills
    repeat apply ConnNew.RISCV64.storeEq
    exact h
  have r := ConnNew.RISCV64.sameReserve a p hs
  have b : (ConnNew.RISCV64.buffer a p (ConnNew.RISCV64.checked a p t)).mem =
      (ConnNew.RISCV64.buffer a p (ConnNew.RISCV64.checked a p u)).mem :=
    HeapAlloc.RISCV64.sameWrites p _ _ (ConnNew.RISCV64.storeEq r _ _ p) _
  unfold ConnNew.RISCV64.result ConnNew.reference
  dsimp only
  split
  · exact r
  split
  · exact ConnNew.RISCV64.samePublish a p r
  split
  · exact storeEq (storeEq b _ _ p) _ _ p
  · exact ConnNew.RISCV64.samePublish a p (storeEq b _ _ p)

def Call.core (c : Call) (x : Address) := c.tail x ∨ c.stateMem.Contains x ∨ c.extra.Contains x
theorem extend (d : Delta p c.core s t) : Delta p c.rest s t :=
  d.widen fun _ g => g.imp_right (fun h => h.imp_right Or.inl)

theorem setupCore (e : Boundary c p s) : Delta p c.core (spills c p s) (setupMem c p s) := by
  apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (fun _ a => .inl (tailPart (i:=48) (by decide) (by decide) a))
  apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (fun _ a => .inl (tailPart (i:=40) (by decide) (by decide) a))
  exact Delta.refl _ _ _

theorem preparedLocal (e : Boundary c p s) : Delta p c.localMem.Contains s (setupMem c p s) := by
  refine (spillChange e).chain (Q:=c.tail) ?_ (fun _ h => tailLocal e h)
  apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (fun _ a => tailPart (i:=48) (by decide) (by decide) a)
  apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (fun _ a => tailPart (i:=40) (by decide) (by decide) a)
  exact Delta.refl _ _ _

def Current (c : Call) (p : Mapping) (s : Machine) :=
  View (loadWord p) c.state (c.frame+56) c.q.allocation (allocated c p s) (word (OnAccepted.start c.q))

theorem current (e : Boundary c p s) (a : ConnNew.RISCV64.Boundary c.alloc p t)
    (eq : t.mem = (setupMem c p s).mem) : Current c p s := by
  have tab : loadWord p t (c.state+1296) = word (OnAccepted.start c.q) :=
    (readFixed e 1296 (by decide) ((preparedLocal e).same eq)).trans e.table
  have v := view a e.valid.inbound
  have mv := sameRead p (sameAllocation c.alloc p eq)
  change View (loadWord p) c.state (c.frame+56) c.q.allocation (ConnNew.RISCV64.result c.alloc p t)
    (loadWord p t (c.state+1296)) at v
  unfold Current allocated View
  unfold View at v
  rwa [mv,tab] at v

theorem allocate (e : Boundary c p s) :
    ∃ x t, SegmentAt c s (startPath c) x ∧ ConnNew.RISCV64.Boundary c.alloc p x ∧
      ConnNew.RISCV64.Run c.alloc p x t ∧ Live c p s t 11 ∧ t.mem = (allocated c p s).mem ∧
      Delta p c.core (spills c p s) t ∧ t.regs.get? .x2 = some c.frame ∧ Current c p s := by
  obtain ⟨x,seg,st,a,eq⟩ := startRun e
  obtain ⟨t,run,st',pc,sp,_,_,mem,foot⟩ := ConnNew.RISCV64.verified a
  have h : Delta p c.core (spills c p s) t := by
    refine ((setupCore e).same eq).chain (Q:=c.alloc.owned) foot ?_
    intro y hy
    rcases hy with g|g|g
    · exact .inr (.inr g)
    · exact .inr (.inl g)
    · obtain ⟨j,hj,rfl⟩ := KeepOutbound.RISCV64.region_member_offset g
      exact .inl (tailPart (i:=56) (by decide) (by decide) ⟨⟨j,hj⟩,rfl⟩)
  have sd : Stable p x t := ⟨st'.registers,st'.tags,st'.effects,st'.cycles,st'.choices,st'.ordinary⟩
  exact ⟨x,t,seg,a,run,⟨st.trans sd,keepImage e (ownedChange e (extend h)) (fun _ v => v),pc⟩,
    Eq.trans mem (sameAllocation c.alloc p eq),h,sp,current e a eq⟩

end Libp2p.OnAccepted.RISCV64
