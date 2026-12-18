import Proofs.StreamOpenRISCV64Finish
import Proofs.StreamOpenRISCV64PathReturned
import Proofs.StreamOpenRISCV64PathClear
import Proofs.StreamOpenRISCV64PathUnused
import Proofs.StreamOpenRISCV64Bound
import Proofs.StreamOpenRISCV64Reserve
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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


def Done (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x1 = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧
  Matches c p s t ∧ Footprint c p s t

theorem abort (e : Boundary c p s) (d : Live c p s t 105) (sp : t.regs.get? .x2 = some c.frame)
    (st : Delta p c.rest (spills c p s) t)
    (eq : (storeWord p t c.actions 0).mem = (result c p s).mem) :
    ∃ u, Chain c p t u (failure c) ∧ Done c p s u := by
  obtain ⟨v,part,h,mem,stack,zero⟩ := stepClear e d rfl sp
  obtain ⟨w,f,stable,pc,sp1,lr,code,done,safe⟩ := finish e h stack (st.same mem) 0 zero
  exact ⟨w,⟨v,part,w,f,rfl⟩,stable,pc,sp1,lr,code,done.trans ((storeEq mem _ _ p).trans eq),safe⟩

theorem noSlot (e : Boundary c p s) (zero : slot c.q = 0) (d : Live c p s t 101)
    (mem : t.mem = (allocated c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Chain c p t u (.code (unusedPath c) :: .drop :: failure c) ∧
      Done c p s u ∧ HeapFree.Outcome c.q.unused := by
  obtain ⟨v,part,st1,args⟩ := stepUnused e d mem st sp
  obtain ⟨w,run,stable,pc,stack,_,delta,eq,free⟩ := callDrop e zero st1 args
  have before : Delta p c.rest (spills c p s) v := st.same (args.2.trans mem.symm)
  have st2 := before.chain delta (fun _ h => .inr h)
  have back : Live c p s w 105 := ⟨stable,keepImage e (ownedChange e st2) (fun _ h => h),pc⟩
  have matchOut : (storeWord p w c.actions 0).mem = (result c p s).mem := by
    refine (storeEq eq _ _ p).trans ?_
    simp only [result,reference,if_pos zero]
    rfl
  obtain ⟨x,f,done⟩ := abort e back stack st2 matchOut
  exact ⟨x,⟨v,part,w,run,f⟩,done,free⟩

theorem released (p : Mapping) (s : Machine) (h : release c.q) :
    storeWord p (StreamFree.RISCV64.result c.dispose p (disposeMem c p s)) c.actions 0 =
      result c p s := by
  by_cases z : StreamMsOut.status (hello c.q) ≠ 0
  · simp only [result,reference,if_neg h.1,if_pos z,disposeMem,abandoned]
    rfl
  · have g := h.2.resolve_left z
    simp only [result,reference,if_neg h.1,if_neg z,if_pos g,disposeMem,abandoned]
    rfl

theorem accepted (p : Mapping) (s : Machine) (h : ready c.q) (ok : StreamPropose.status c.q.offer = 0) :
    storeWord p (offered c p s) c.actions (slot c.q) = result c p s := by
  simp only [result,reference,if_neg h.1,if_neg (not_not_intro h.2),if_neg (not_not_intro ok)]
  rfl

end Libp2p.StreamOpen.RISCV64
