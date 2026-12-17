import Proofs.McPutRISCV64Loop
import Proofs.McPutRISCV64Publish
import Proofs.McPutRISCV64Calls
import Proofs.McPutRISCV64Fill0
import Proofs.McPutRISCV64Fill1
import Proofs.McPutRISCV64Fill2
noncomputable section
namespace Libp2p.McPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => simp at len
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' (Nat.succ.inj len)






theorem unique (a : Run c p s t) (b : Run c p s u) : t = u := by
  obtain ⟨x,y,z,v,i,ev,k,bd,h,last⟩ := a
  obtain ⟨x',y',z',v',i',ev',k',_,h',last'⟩ := b
  cases segment_unique i i' rfl
  have eq : y = y' := by
    unfold Eviction at ev ev'
    by_cases f : full c.q
    · rw [if_pos f] at ev ev'
      obtain ⟨_,seg,_,r⟩ := ev
      obtain ⟨_,seg',_,r'⟩ := ev'
      cases segment_unique seg seg' rfl
      exact McDropTail.RISCV64.unique r r'
    rw [if_neg f] at ev ev'
    exact ev.symm.trans ev'
  cases eq
  cases segment_unique k k' rfl
  cases insertUnique bd h h'
  exact segment_unique last last' rfl

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Delta p c.owned s t := by
  obtain ⟨x,hx,lx,mx,x2,x10,x11⟩ := startRun e
  obtain ⟨y,hy,ly,my,y2⟩ := removeOld e lx mx x2 x10 x11
  obtain ⟨z,v,hz,bd,hv,lv,mv,v2⟩ := insertNew e ly my y2
  obtain ⟨a,ha,la,ma,a2,a10,a11,a13,a14⟩ := reload e lv mv v2
  obtain ⟨b,hb,lb,mb,pb,b2,b10,b11,b13,b14⟩ :=
    firstWords e la ma ((indexedPost e).same ma) a2 a10 a11 a13 a14
  obtain ⟨d,hd,ld,md,pd,d2,d10,d11,d13,d14⟩ := lastWords e lb mb pb b2 b10 b11 b13 b14
  obtain ⟨g,hg,lg,mg,pg,g2,g10,g11,g13,g14⟩ := stampWords e ld md pd d2 d10 d11 d13 d14
  obtain ⟨o,ho,lo,mo,o2,o10,o13,o14,o15⟩ := setup e lg pg g2 g10 g11 g13 g14
  obtain ⟨a',ha',la',ma',pa',a2',a10',a13'⟩ := reset e lo (mo.trans mg) (pg.same mo) o2 o10 o13 o14 o15
  obtain ⟨j,hj,lj,mj,j2,j10,j13⟩ := testRun e la' pa' a2' a10' a13'
  obtain ⟨k,hk,lk,mk,k2,k10,k13⟩ := normalize e lj j2 j10 j13
  obtain ⟨u,hu,lu,mu,du,u2⟩ := commitRun e lk ((mk.trans mj).trans ma') (pa'.same (mk.trans mj)) k2 k10 k13
  obtain ⟨w,hw,st,pc,sp,lr,status,mw⟩ := restore e lu u2 du
  have body : SegmentAt c a (fillPath c) o := Segment.append hb (Segment.append hd (Segment.append hg ho))
  have last : SegmentAt c k (exitPath c) w := Segment.append hu hw
  exact ⟨w,⟨x,y,z,v,hx,hy,hz,bd,hv,Segment.append (Segment.append (Segment.append (Segment.append (Segment.append ha body) ha') hj) hk) last⟩,
    st,pc,sp,lr,status,mw.trans mu,(ownedChange e du).same mw⟩

end Libp2p.McPut.RISCV64
