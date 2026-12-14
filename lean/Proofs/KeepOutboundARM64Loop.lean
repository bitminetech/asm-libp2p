import Proofs.KeepOutboundARM64Swap
import Proofs.KeepOutboundARM64Scans
import Proofs.KeepOutboundARM64Start

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}

/-- Simulate on predicates so that each edge selects one access trace for all
    entry states realizing the same public context. -/
abbrev Predicate := State → State → Prop

def Carries (c : Context) (before : Predicate) (tr : List Access) (after : Predicate) :=
  ∀ s t, Entry c s → before s t → ∃ u, Steps c tr t u ∧ after s u

def simulation (c : Context) : Simulation c.input Predicate Access where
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
      refine ⟨_,[plain c 15,plain c 16] ++ invokeTrace c 0 c.input.peers i ++ [plain c 24,plain c 25,plain c 26],?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨u,r,next⟩ := counted e h pc inside le known
      exact ⟨u,r,next⟩
    | start le =>
      refine ⟨_,[plain c 15,plain c 16,plain c 27,plain c 28],?_,by change _ ≤ 16; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := test15 h pc
      change a.pc = atSite c.base (if prefixSize c.input ≤ prefixSize c.input then 27 else 17) at pa
      rw [if_pos (Nat.le_refl _)] at pa
      obtain ⟨u,ru,next⟩ := enterSearch ha pa
      exact ⟨u,(ra.join ru),next⟩
    | @skip ps i j k valid need inside bit =>
      refine ⟨_,[plain c 29,plain c 30,plain c 31,plain c 32] ++ invokeTrace c 1 ps i ++ [plain c 40] ++ [plain c 56,plain c 57],?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := scanRight e h pc need inside bit
      obtain ⟨u,ru,next⟩ := skipToHead ha e inside pa
      exact ⟨u,(ra.join ru),next⟩
    | @candidate ps i j k valid need inside bit =>
      refine ⟨_,[plain c 29,plain c 30,plain c 31,plain c 32] ++ invokeTrace c 1 ps i ++ [plain c 40],?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := scanRight e h pc need inside bit
      refine ⟨a,ra,?_⟩
      exact ⟨⟨ha.toLive,ha.array,ha.kept,ha.size,ha.total,ha.forward,
        fun _ => ha.reverse (by intro bad;cases bad),ha.quota,ha.node⟩,pa⟩
    | @retain ps i j k valid bit =>
      refine ⟨_,[plain c 41,plain c 42] ++ invokeTrace c 2 ps j ++ [plain c 50],?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := scanLeft e h pc bit
      exact ⟨a,ra,ha,pa⟩
    | @swap ps i j k valid bit room =>
      refine ⟨_,[plain c 41,plain c 42] ++ invokeTrace c 2 ps j ++ [plain c 50] ++ [element c 51 i false,element c 52 j false,element c 53 j true,element c 54 i true,plain c 55,plain c 56,plain c 57],?_,by change _ ≤ 64; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := scanLeft e h pc bit
      have hi : i < c.input.peers.length := valid.2.2.2.1
      have le : j+1 ≤ prefixSize c.input := valid.2.2.2.2.1
      have hj : j < c.input.peers.length := Nat.lt_of_lt_of_le le (Nat.min_le_right _ _)
      obtain ⟨b,rb,hb,pb⟩ := swapCells e ha pa hi hj
      obtain ⟨u,ru,next⟩ := afterSwap e hb pb hi room
      exact ⟨u,((ra.join rb).join ru),next⟩
  stop := by
    intro q p why inv
    subst p
    cases why with
    | enough valid met =>
      refine ⟨_,[plain c 29,plain c 30],?_,by change _ ≤ 16; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := test29 h pc
      dsimp only at pa
      rw [if_pos met] at pa
      exact ⟨a,ra,ha.toLive,pa⟩
    | exhausted valid need =>
      refine ⟨_,[plain c 29,plain c 30,plain c 31,plain c 32],?_,by change _ ≤ 16; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := test29 h pc
      dsimp only at pa
      rw [if_neg (Nat.not_le_of_gt need)] at pa
      obtain ⟨b,rb,hb,pb⟩ := test31 ha pa
      dsimp only at pb
      rw [if_pos (Nat.le_refl _)] at pb
      exact ⟨b,ra.join rb,hb.toLive,pb⟩
    | full valid =>
      refine ⟨_,[plain c 41],?_,by change _ ≤ 16; exact of_decide_eq_true rfl,rfl⟩
      intro s t e ⟨h,pc⟩
      obtain ⟨a,ra,ha,pa⟩ := testReverse h pc
      exact ⟨a,ra,ha.toLive,pa⟩

theorem throughLoop (c : Context) :
    ∃ tr : List Access, tr.length ≤ 64 * (c.input.peers.length + prefixSize c.input) + 47 ∧
      ∀ s, Entry c s → ∃ t, Steps c tr s t ∧ Done c s (adjust c.input) t := by
  obtain ⟨p,b,loop,bound,done⟩ := loopBound (simulation c)
    (s:=fun s => Inv c s ⟨.count,c.input.peers,0,0,0⟩) rfl
  change p = (fun s => Done c s (adjust c.input)) at done
  subst p
  let a := saveEvents c.base c.stack ++ initEvents c.base c.limits
  refine ⟨a++b,?_,?_⟩
  · rw [List.length_append,show a.length = 15 from rfl];omega
  · intro s e
    obtain ⟨u,start,inv⟩ := beginLoop e
    obtain ⟨t,run,done⟩ := loop s u e inv
    exact ⟨t,start.join run,done⟩

end Libp2p.KeepOutbound.ARM64
