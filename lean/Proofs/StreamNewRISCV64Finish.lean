import Proofs.StreamNewRISCV64Populate
import Proofs.StreamNewRISCV64Index
import Proofs.StreamNewRISCV64Back
noncomputable section
namespace Libp2p.StreamNew.RISCV64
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

theorem sameRows (c : Call) (p : Mapping) (eq : t.mem = u.mem) :
    (populate (storeWord p) c.state c.q t).mem = (populate (storeWord p) c.state c.q u).mem := by
  unfold populate
  repeat apply storeEq
  exact eq

def full (c : Call) (p : Mapping) (s : Machine) :=
  install c p (populate (storeWord p) c.state c.q (checked c p s))

theorem select (e : Boundary c p s) (l : Live c p s t 20)
    (me : t.mem = (checked c p s).mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ z, SegmentAt c t (test c) z ∧ ∃ v w,
      (if slot c.q = 0 then z = v else SegmentAt c z (publishPath c) v) ∧
      (if slot c.q = 0 ∨ c.q.head = -1 then v = w else SegmentAt c v (backPath c) w) ∧
      Live c p s w 73 ∧ w.mem = (result c p s).mem ∧ w.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) w := by
  obtain ⟨z,sel,l,mem,sp,sl⟩ := testSlot e l me sp
  refine ⟨z,sel,?_⟩
  change Live c p s z (if slot c.q = 0 then 73 else 23) at l
  by_cases nz : slot c.q = 0
  · rw [if_pos nz] at l
    refine ⟨z,z,by rw [if_pos nz],by rw [if_pos (.inl nz)],l,?_,sp,(slotRest e).same mem⟩
    rw [result,reference,if_pos nz]; exact mem
  rw [if_neg nz] at l
  obtain ⟨x,a,l,m,sp,st,r,sl,row,co,val⟩ := identify e l mem sp sl
  obtain ⟨y,b,l,m',f,sp,st,sl,co,hd⟩ := putRow e l nz ((ready e).same m) sp st r sl row co val
  obtain ⟨u,d,l,mi,sp,st,idx,co,hd,base⟩ := computeIndex e l nz f sp st sl co hd
  obtain ⟨v,g,l,mv,delta,sp,st,idx,hd,base⟩ := connect e l (f.same mi) sp st idx co hd base
  have path : SegmentAt c z (publishPath c) v := Segment.append (Segment.append (Segment.append a b) d) g
  have eq : v.mem = (full c p s).mem :=
    mv.trans (storeEq (storeEq (mi.trans (m'.trans (sameRows c p m))) _ _ _) _ _ _)
  by_cases prev : c.q.head = -1
  · rw [if_pos prev] at l
    refine ⟨v,v,by rw [if_neg nz]; exact path,by rw [if_pos (.inr prev)],l,?_,sp,delta⟩
    rw [result,reference,if_neg nz,link,if_pos prev]
    exact eq
  rw [if_neg prev] at l
  obtain ⟨w,seg,lv,mw,delta,sp⟩ := back e l prev delta sp st idx hd base
  refine ⟨v,w,by rw [if_neg nz]; exact path,by rw [if_neg (not_or.mpr ⟨nz,prev⟩)]; exact seg,lv,?_,sp,delta⟩
  rw [result,reference,if_neg nz,link,if_neg prev]
  exact mw.trans (storeEq eq _ _ _)

end Libp2p.StreamNew.RISCV64
