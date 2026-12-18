import Proofs.OnOpenStreamRISCV64PathRequest
import Proofs.OnOpenStreamRISCV64PathCheckRoom
import Proofs.OnOpenStreamRISCV64PathReport
import Proofs.OnOpenStreamRISCV64Finish
import Proofs.OnOpenStreamRISCV64NotifyCall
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

def Returns (c : Call) (p : Mapping) (s u expected : Machine) :=
  Stable p s u ∧ u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
  u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧
  u.mem = expected.mem ∧ Delta p c.owned s u

theorem onFailure (e : Boundary c p s) (bad : failed c.q) (f : Searched c p s h)
    (pend : Pending c p h m) (prev : Delta p c.rest (spills c p s) m)
    {why : Word} (reason : loadWord p m (c.frame+40) = why)
    (l : Live c p s t 68) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Chain c p t u (failureRoute c) ∧ Returns c p s u (report c p m why) := by
  obtain ⟨a,req,h1,x1⟩ := stepRequest e l mem (prev.same mem) sp
  obtain ⟨b,act,l2,m2,d2,sp2,code,r,info⟩ := notifyCall e bad f pend prev reason h1 x1
  obtain ⟨g,chk,l3,m3,sp3⟩ := stepCheckRoom e l2 m2 sp2 code
  by_cases fit : ShellEvent.Fits (action c.q)
  · have z : ¬ ShellEvent.status (action c.q) ≠ 0#64 := by simp [ShellEvent.status,fit]
    rw [if_neg z] at l3
    obtain ⟨off,count⟩ := info fit
    obtain ⟨j,rep,l4,m4,sp4⟩ := stepReport e fit why off count r l3 m3 (d2.same m3) sp3
    have d := Delta.set e d2 (actionWrite e fit 16 (by decide) (by decide))
      (fun _ a => .inr (.inr (.inl (payload e fit 16 (by decide) a)))) c.q.tag
    have d := Delta.set e d (actionWrite e fit 24 (by decide) (by decide))
      (fun _ a => .inr (.inr (.inl (payload e fit 24 (by decide) a)))) why
    obtain ⟨u,done,st,pc,stack,lr,status,eq,safe⟩ := finish e l4 sp4 (d.same m4)
    refine ⟨u,?_,st,pc,stack,lr,status,?_,safe⟩
    · unfold failureRoute
      rw [if_pos fit]
      exact ⟨a,req,b,act,g,chk,j,rep,u,done,rfl⟩
    · simp only [report,failure,if_pos fit]
      exact eq.trans m4
  · have z : ShellEvent.status (action c.q) ≠ 0#64 := by simp [ShellEvent.status,fit]
    rw [if_pos z] at l3
    obtain ⟨u,done,st,pc,stack,lr,status,eq,safe⟩ := finish e l3 sp3 (d2.same m3)
    refine ⟨u,?_,st,pc,stack,lr,status,?_,safe⟩
    · unfold failureRoute
      rw [if_neg fit]
      exact ⟨a,req,b,act,g,chk,u,done,rfl⟩
    · simp only [report,failure,if_neg fit]
      exact eq.trans m3

end Libp2p.OnOpenStream.RISCV64
