import Proofs.KeepOutboundX86_64Swap
import Proofs.KeepOutboundX86_64Scans
import Proofs.KeepOutboundX86_64Start

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

/-- Simulate on predicates so that each edge selects one access trace for all
    entry states realizing the same public context. -/
abbrev Predicate := Cpu → Cpu → Prop

def Carries (c : Context) (before : Predicate) (tr : List Event) (after : Predicate) :=
  ∀ s t, Entry c s → before s t → ∃ u, Steps c tr t u ∧ after s u

def simulation (c : Context) : Simulation c.input Predicate Event where
  run := Carries c
  join := by
    intro p q r a b left right s t e h
    obtain ⟨u,l,mid⟩ := left s t e h
    obtain ⟨v,r,last⟩ := right s u e mid
    exact ⟨v,l.join r,last⟩
  inv q p := p = fun s => Inv c s q
  done ps p := p = fun s => Done c s ps
  step := by
    intro q q' p edge inv
    subst p
    cases edge with
    | @counted i k inside le bit known =>
      refine ⟨_,countTrace c i,?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨u,r,next⟩ := counted e h pc inside le known
      exact ⟨u,r,next⟩
    | start le =>
      refine ⟨_,[slotOp c 56 false 1,plain c 60,plain c 63,slotOp c 107 true 1,slotOp c 111 true 2],?_,by change _ ≤ 16; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,_,pa⟩ := guard17 e h pc
      dsimp only at pa
      rw [if_pos (Nat.le_refl _)] at pa
      obtain ⟨u,ru,next⟩ := enterSearch e ha pa
      exact ⟨u,(ra.join ru),next⟩
    | @skip ps i j k valid need inside bit =>
      refine ⟨_,rightTrace c ps i ++ [incIndex c 254,plain c 258],?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := scanRight e h pc need inside bit
      obtain ⟨u,ru,next⟩ := skipToHead ha e inside pa
      exact ⟨u,(ra.join ru),next⟩
    | @candidate ps i j k valid need inside bit =>
      refine ⟨_,rightTrace c ps i,?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := scanRight e h pc need inside bit
      refine ⟨a,ra,?_⟩
      exact ⟨⟨ha.toLive,ha.array,ha.held,ha.size,ha.total,ha.forward,
        fun _ => ha.reverse (by intro bad;cases bad)⟩,pa⟩
    | @retain ps i j k valid bit =>
      refine ⟨_,leftTrace c ps j,?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := scanLeft e h pc bit
      exact ⟨a,ra,ha,pa⟩
    | @swap ps i j k valid bit room =>
      refine ⟨_,leftTrace c ps j ++ swapTrace c i j ++ [incIndex c 254,plain c 258],?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := scanLeft e h pc bit
      have hi : i < c.input.peers.length := valid.2.2.2.1
      have le : j+1 ≤ prefixSize c.input := valid.2.2.2.2.1
      have hj : j < c.input.peers.length := Nat.lt_of_lt_of_le le (Nat.min_le_right _ _)
      obtain ⟨b,rb,hb,pb⟩ := swap e ha pa hi hj room
      obtain ⟨u,ru,next⟩ := skipToHead hb e hi pb
      exact ⟨u,((ra.join rb).join ru),next⟩
  stop := by
    intro q p why inv
    subst p
    cases why with
    | enough valid met =>
      refine ⟨_,[slotOp c 116 false 3,plain c 121],?_,by change _ ≤ 16; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := guard32 e h pc
      dsimp only at pa
      rw [if_pos met] at pa
      exact ⟨a,ra,ha.toLive,pa⟩
    | exhausted valid need =>
      refine ⟨_,[slotOp c 116 false 3,plain c 121,slotOp c 127 false 1,plain c 131,plain c 134],?_,by change _ ≤ 16; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := guard32 e h pc
      dsimp only at pa
      rw [if_neg (Nat.not_le_of_gt need)] at pa
      obtain ⟨b,rb,hb,_,pb⟩ := guard34 e ha pa
      dsimp only at pb
      rw [if_pos (Nat.le_refl _)] at pb
      exact ⟨b,ra.join rb,hb.toLive,pb⟩
    | full valid =>
      refine ⟨_,[slotOp c 174 false 2,plain c 179,plain c 182],?_,by change _ ≤ 16; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,_,pa⟩ := guard46 e h pc (by intro bad;cases bad)
      exact ⟨a,ra,ha.toLive,pa⟩

theorem throughLoop (c : Context) :
    ∃ tr : List Event, tr.length ≤ 64 * (c.input.peers.length + prefixSize c.input) + 49 ∧
      ∀ s, Entry c s → ∃ t, Steps c tr s t ∧ Done c s (adjust c.input) t := by
  obtain ⟨p,b,loop,bound,done⟩ := loopBound (simulation c)
    (s:=fun s => Inv c s ⟨.count,c.input.peers,0,0,0⟩) rfl
  change p = (fun s => Done c s (adjust c.input)) at done
  subst p
  let a := saveTrace c ++ initTrace c
  refine ⟨a++b,?_,?_⟩
  · rw [List.length_append,show a.length = 17 from rfl];omega
  · intro s e
    obtain ⟨u,start,inv⟩ := beginLoop e
    obtain ⟨t,run,done⟩ := loop s u e inv
    exact ⟨t,start.join run,done⟩

end Libp2p.KeepOutbound.X86_64
