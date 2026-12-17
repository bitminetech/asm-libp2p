import Proofs.OnDialRISCV64Factor
import Proofs.OnDialRISCV64Compute
import Proofs.OnDialRISCV64Copy
import Proofs.OnDialRISCV64Mode
import Proofs.OnDialRISCV64TCP
import Proofs.OnDialRISCV64Pending
import Proofs.OnDialRISCV64Small
import Proofs.OnDialRISCV64DialFailed
import Proofs.OnDialRISCV64DialAction
import Proofs.OnDialRISCV64Undo
import Proofs.OnDialRISCV64Restore
noncomputable section
namespace Libp2p.OnDial.RISCV64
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
  obtain ⟨x,y,z,v,i,_,j,k,h,last⟩ := a
  obtain ⟨x',y',z',v',i',_,j',k',h',last'⟩ := b
  cases segment_unique i i' rfl
  cases ConnNew.RISCV64.unique j j'
  cases segment_unique k k' rfl
  have eq : v = v' := by
    unfold Rollback at h h'
    by_cases fail : drop c.q
    · rw [if_pos fail] at h h'
      exact ConnFree.RISCV64.unique h.2 h'.2
    rw [if_neg fail] at h h'
    exact h.symm.trans h'
  cases eq
  exact segment_unique last last' rfl

def Final (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 94 ∧ t.regs.get? .x2 = some c.frame ∧
    t.mem = (result c p s).mem ∧ Delta p c.rest (spills c p s) t

theorem finishRun (e : Boundary c p s) (l : Live c p s t 14)
    (mem : t.mem = (allocated c p s).mem) (h : Delta p c.core (spills c p s) t)
    (sp : t.regs.get? .x2 = some c.frame) (v : Current c p s) :
    ∃ z w, SegmentAt c t (postPath c) z ∧ Rollback c p z w ∧ Final c p s w := by
  obtain ⟨a,j,d,ma,a2,a10,a11,a12,a13⟩ := reload e l mem h v sp
  obtain ⟨b,k,f,mb,b2,b10,b11,b12,b13,b14,b15,b16,b17⟩ :=
    resume e d (h.same ma) a2 a10 a11 a12 a13
  have head : SegmentAt c t (resumePath c) b := Segment.append j k
  have m := mb.trans (ma.trans mem)
  have st := extend (h.same mem.symm)
  unfold postPath
  by_cases z : offset c.q = 0
  · rw [if_pos z]
    rw [if_neg (show ¬offset c.q ≠ 0#64 from fun w => w z)] at f
    obtain ⟨u,p,du,mu,u2,u5,u12,u14,u15,u17⟩ := small e f b2 b12 b14 b15 b16 b17
    have keep : ¬ drop c.q := fun fail => fail.1 z
    by_cases no : room c.q < 32
    · rw [if_pos no,List.append_nil]
      rw [if_pos no] at du
      have eq := mu.trans m
      refine ⟨u,u,Segment.append head p,by rw [Rollback,if_neg keep],du,u2,?_,st.same eq⟩
      rw [result,reference,if_pos z,if_pos no]
      exact eq
    rw [if_neg no] at du ⊢
    have fit := Nat.le_of_not_lt no
    obtain ⟨w,r,dw,mw,w2⟩ := sendFailed e du fit (mu.trans m) u2 u5 u12 u14 u15 u17
    refine ⟨w,w,Segment.append head (Segment.append p r),by rw [Rollback,if_neg keep],dw,w2,?_,
      (failedSafe e st fit).same mw⟩
    rw [result,reference,if_pos z,if_neg no]
    exact mw
  rw [if_neg z]
  rw [if_pos (show offset c.q ≠ 0#64 from z)] at f
  obtain ⟨u,p1,du,mu,u2,u5,u10,u11,u12,u13,u14,u15,u16,u17⟩ :=
    moveAddress e f m (st.same m) z b2 b10 b11 b12 b13 b14 b15 b16 b17
  have adr := st.chain (fieldChanges e z) (fun _ g => .inr (.inl (fieldState e z g)))
  obtain ⟨n,p2,dn,mn,n2,n5,n10,n11,n12,n13,n14,n15,n16⟩ :=
    copyRun e z c.q.idLen (Nat.le_refl _) du (adr.same mu) mu u2 u5 u10 u11 u12 u13 u14 u15 u16 u17
  have cfg := configuredRest e z st
  obtain ⟨o,p3,do',mo,o2,o5,o10,o11,o12,o13,o14,o15,o16⟩ :=
    checkMode e dn (cfg.same mn) n2 n5 n10 n11 n12 n13 n14 n15 n16
  have pre := Segment.append (Segment.append p1 p2) p3
  have memO : o.mem = (configured c p s).mem := mo.trans mn
  by_cases tcp : c.q.transport = 0
  case neg =>
    rw [if_neg (show c.q.transport ≠ 0#64 from tcp)] at do'
    rw [if_neg tcp]
    obtain ⟨w,part,dw,mw,w2⟩ := markPending e do' z memO (cfg.same memO) o2 o5 o11
    have keep : ¬drop c.q := fun fail => tcp fail.2.1
    refine ⟨w,w,Segment.append head (Segment.append pre part),by rw [Rollback,if_neg keep],
      dw,w2,?_,(pendingSafe e z cfg).same mw⟩
    rw [result,reference,if_neg z]
    dsimp only
    rw [if_neg tcp]
    exact mw
  rw [if_pos (show c.q.transport = 0#64 from tcp)] at do'
  rw [if_pos tcp]
  obtain ⟨hdr,tab⟩ := afterSetup e z tcp v
  obtain ⟨g,r,dg,mg,g2,g5,g6,g10,g11,g12,g13,g14,g15⟩ :=
    selectTCP e do' z ((congrFun (sameRead p memO) _).trans hdr) o2 o5 o10 o11 o12 o13 o14 o15 o16
  have mg' := mg.trans memO
  by_cases no : room c.q < 56
  · rw [if_pos no] at dg ⊢
    obtain ⟨x,w,undo,back,dw,mw,safe,w2⟩ := releaseSlot e ⟨z,tcp,no⟩ dg mg' (cfg.same mg') g2 g10
    refine ⟨x,w,Segment.append head (Segment.append pre (Segment.append r undo)),back,dw,w2,?_,safe⟩
    rw [result,reference,if_neg z]
    dsimp only
    rw [if_pos tcp,if_pos no]
    exact mw
  rw [if_neg no] at dg ⊢
  have fit := Nat.le_of_not_lt no
  obtain ⟨x,d1,dx,mx,x2,x5,x6,x7,x12,x13,x14,x15,x17⟩ :=
    factor e dg mg' tab g2 g5 g6 g10 g12 g13 g14 g15 g11
  obtain ⟨y,d2,dy,my,y2,y5,y12,y14,y15,y17,y13⟩ :=
    compute e dx z x2 x5 x6 x7 x12 x13 x14 x15 x17
  obtain ⟨w,d3,dw,mw,w2⟩ := sendDial e dy fit (my.trans mx) (cfg.same (my.trans mx)) y2 y5 y12 y14 y15 y17 y13
  have dialQueued : SegmentAt c g (dialPath c) w := Segment.append d1 (Segment.append d2 d3)
  have keep : ¬drop c.q := fun fail => no fail.2.2
  refine ⟨w,w,Segment.append head (Segment.append pre (Segment.append r dialQueued)),by rw [Rollback,if_neg keep],
    dw,w2,?_,(dialSafe e cfg fit).same mw⟩
  rw [result,reference,if_neg z]
  dsimp only
  rw [if_pos tcp,if_neg no]
  exact mw

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Delta p c.owned s t := by
  obtain ⟨x,y,i,a,j,l,m,h,sp,v⟩ := allocate e
  obtain ⟨z,u,k,back,exit,u2,mu,safe⟩ := finishRun e l m h sp v
  obtain ⟨w,last,st,pc,w2,ra,zero,mw⟩ := restore e exit u2 safe
  exact ⟨w,⟨x,y,z,u,i,a,j,k,back,last⟩,st,pc,w2,ra,zero,mw.trans mu,(ownedChange e safe).same mw⟩

end Libp2p.OnDial.RISCV64
