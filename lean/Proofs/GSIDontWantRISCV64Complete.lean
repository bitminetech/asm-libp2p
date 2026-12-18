import Proofs.GSIDontWantRISCV64Start
import Proofs.GSIDontWantRISCV64Init
import Proofs.GSIDontWantRISCV64Restore
import Proofs.GSIDontWantRISCV64Loop
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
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


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}
theorem enter (e : Boundary c p s) :
    ∃ u, Chain c p s u (.code (startPath c) :: (if c.q.threshold = 0 then [] else [.code (thresholdPath c)])) ∧
      Live c p s u (if active c.q then 8 else 52) ∧ u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request := by
  obtain ⟨v,run,d,mem,sp,state,input,th⟩ := start e
  by_cases hz : c.q.threshold = 0
  · rw [if_pos (show c.q.threshold = 0#64 from hz)] at d
    rw [if_pos hz,if_neg (show ¬active c.q from fun h => h.1 hz)]
    exact ⟨v,⟨v,run,rfl⟩,d,mem,sp,state,input⟩
  rw [if_neg (show c.q.threshold ≠ 0#64 from hz)] at d
  obtain ⟨u,step,d,rest⟩ := cutoff e d mem sp state input th
  have eq : c.q.length.toNat < c.q.threshold.toNat ↔ ¬active c.q := by
    simp only [active,and_iff_right hz]; bv_omega
  simp only [eq,ite_not] at d
  rw [if_neg hz]
  exact ⟨u,⟨v,run,u,step,rfl⟩,d,rest⟩

theorem execute (e : Boundary c p s) :
    ∃ u, Chain c p s u ((.code (startPath c) :: (if c.q.threshold = 0 then [] else [.code (thresholdPath c)])) ++
      (if active c.q then .code (beginScanPath c) :: scan c c.q.start c.q.first c.q.rows else [])) ∧
      Live c p s u 52 ∧ u.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) u ∧ u.mem = (result c p s).mem := by
  obtain ⟨v,path,d,mem,sp,state,input⟩ := enter e
  by_cases ok : active c.q
  · rw [if_pos ok] at d
    obtain ⟨w,run,d,mem,sp,state,input,num,ix,loc⟩ := prepareLoop e d mem sp state input
    obtain ⟨u,tail,d,sp,st,out⟩ := loop e c.q.rows d mem sp state input num ix loc
      ((Delta.refl _ _ _).same mem) (e.rows ok) e.valid.count
    rw [if_pos ok,result,if_pos ok]
    exact ⟨u,append path ⟨w,run,tail⟩,d,sp,st,out⟩
  rw [if_neg ok] at d
  rw [if_neg ok,List.append_nil,result,if_neg ok]
  exact ⟨v,path,d,sp,(Delta.refl _ _ _).same mem,mem⟩

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Delta p c.owned s t := by
  obtain ⟨v,body,d,sp,st,memory⟩ := execute e
  obtain ⟨u,last,abi,pc,stack,ra,status,mem⟩ := restore e d sp st
  exact ⟨u,append body (js:=[.code (exitPath c)]) ⟨u,last,rfl⟩,abi,pc,stack,ra,status,
    mem.trans memory,(ownedChange e st).same mem⟩

end Libp2p.GSIDontWant.RISCV64
