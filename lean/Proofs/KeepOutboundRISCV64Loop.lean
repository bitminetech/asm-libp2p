import Proofs.KeepOutboundRISCV64Grants
import Proofs.KeepOutboundRISCV64Schedule

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


abbrev Predicate := Mapping → Machine → (Fin 13 → Address) → Machine → Prop

def Carries (c : Call) (before : Predicate) (tr : List Observation) (after : Predicate) :=
  ∀ p s saved t, Entry c p s saved → before p s saved t →
    ∃ u, Prefix c p t tr u ∧ Safe c tr ∧ after p s saved u

def simulation (c : Call) : Simulation c.input Predicate Observation where
  run := Carries c
  join := by
    intro a b f xs ys left right p s saved t e h
    obtain ⟨u,l,g,mid⟩ := left p s saved t e h
    obtain ⟨v,r,w,last⟩ := right p s saved u e mid
    exact ⟨v,l.append r,g.join w,last⟩
  inv q f := f = fun p s saved => Inv c p s saved q
  done ps f := f = fun p s saved => Done c p s saved ps
  step := by
    intro q q' f edge inv
    subst f
    cases edge with
    | @counted x n inside _ bit known =>
      refine ⟨_,countTrace c x,?_,by change _ ≤ 64;exact of_decide_eq_true rfl,rfl⟩
      intro p s saved t e ⟨h,l⟩
      obtain ⟨u,r,next⟩ := counted e h l inside known
      exact ⟨u,r,((staticSafe e [23]).join (invokeSafe e 0 h.data.perm known)).join
        (staticSafe e [31,32,33]),next⟩
    | start _ =>
      refine ⟨_,[23,34,35].map (eventAt c),?_,by change _ ≤ 16;exact of_decide_eq_true rfl,rfl⟩
      intro p s saved t e ⟨h,l⟩
      obtain ⟨u,r,next⟩ := toSearch e h l
      exact ⟨u,r,staticSafe e _,next⟩
    | @skip ps x y n valid need inside bit =>
      refine ⟨_,rightTrace c ps x ++ [eventAt c 65,eventAt c 66],?_,
        by change _ ≤ 64;exact of_decide_eq_true rfl,rfl⟩
      intro p s saved t e ⟨h,l⟩
      obtain ⟨a,ra,ha,la⟩ := scanRight e h l valid.2.1 need inside bit
      obtain ⟨u,r,next⟩ := skipToHead e ha la
      have safe := ((staticSafe e [36,37]).join (invokeSafe e 1 valid.1 bit)).join (staticSafe e [45])
      exact ⟨u,ra.append r,safe.join (staticSafe e [65,66]),next⟩
    | @candidate ps x y n valid need inside bit =>
      refine ⟨_,rightTrace c ps x,?_,by change _ ≤ 64;exact of_decide_eq_true rfl,rfl⟩
      intro p s saved t e ⟨h,l⟩
      obtain ⟨a,ra,ha,la⟩ := scanRight e h l valid.2.1 need inside bit
      have safe := ((staticSafe e [36,37]).join (invokeSafe e 1 valid.1 bit)).join (staticSafe e [45])
      exact ⟨a,ra,safe,becomeReverse ha,la⟩
    | @retain ps x y n valid bit =>
      refine ⟨_,leftTrace c ps y,?_,by change _ ≤ 64;exact of_decide_eq_true rfl,rfl⟩
      intro p s saved t e ⟨h,l⟩
      obtain ⟨a,ra,ha,la⟩ := scanLeft e h l valid.2.2.2.2.1 bit
      have safe := ((staticSafe e [46,47]).join (invokeSafe e 2 valid.1 bit)).join (staticSafe e [55])
      exact ⟨a,ra,safe,ha,la⟩
    | @swap ps x y n valid bit _ =>
      refine ⟨_,leftTrace c ps y ++ swapTrace c x y,?_,by change _ ≤ 64;exact of_decide_eq_true rfl,rfl⟩
      intro p s saved t e ⟨h,l⟩
      have hx : x < c.input.peers.length := valid.2.2.2.1
      have le : y+1 ≤ prefixSize c.input := valid.2.2.2.2.1
      have hy : y < c.input.peers.length := Nat.lt_of_lt_of_le le (Nat.min_le_right _ _)
      obtain ⟨a,ra,ha,la⟩ := scanLeft e h l le bit
      obtain ⟨u,r,next⟩ := swap e ha la hx hy
      have safe := ((staticSafe e [46,47]).join (invokeSafe e 2 valid.1 bit)).join (staticSafe e [55])
      exact ⟨u,ra.append r,safe.join (swapSafe e hx hy),next⟩
  stop := by
    intro q f why inv
    subst f
    cases why with
    | enough valid met =>
      refine ⟨_,[eventAt c 36],?_,by change _ ≤ 16;exact of_decide_eq_true rfl,rfl⟩
      intro p s saved t e ⟨h,l⟩
      obtain ⟨a,g⟩ := quotaGuard e h l valid.2.1
      rw [if_pos met] at g
      exact ⟨a,.next g.step (.nil _),staticSafe e [36],g.live,g.regs h.sp,h.data.same g.mem⟩
    | exhausted valid need =>
      refine ⟨_,[eventAt c 36,eventAt c 37],?_,by change _ ≤ 16;exact of_decide_eq_true rfl,rfl⟩
      intro p s saved t e ⟨h,l⟩
      obtain ⟨a,g⟩ := quotaGuard e h l valid.2.1
      rw [if_neg (Nat.not_le.mpr need)] at g
      obtain ⟨u,z⟩ := sizeGuard e (h.flow g) g.live (Nat.le_refl _)
      rw [if_pos (Nat.le_refl _)] at z
      exact ⟨u,.next g.step (.next z.step (.nil _)),staticSafe e [36,37],z.live,
        z.regs (g.regs h.sp),h.data.same (z.mem.trans g.mem)⟩
    | full valid =>
      refine ⟨_,[eventAt c 46],?_,by change _ ≤ 16;exact of_decide_eq_true rfl,rfl⟩
      intro p s saved t e ⟨h,l⟩
      obtain ⟨u,z⟩ := reverseGuard e h l (Nat.zero_le _)
      rw [if_pos rfl] at z
      exact ⟨u,.next z.step (.nil _),staticSafe e [46],z.live,z.regs h.sp,h.data.same z.mem⟩

def exitPath : List (Fin 83) := [67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82]

theorem serial (c : Call) :
    ∃ tr : List Observation, tr.length ≤ 64 * (c.input.peers.length + prefixSize c.input) + 71 ∧
      ∀ p s saved, Entry c p s saved → ∃ t, Prefix c p s tr t ∧ Safe c tr ∧ Post c p s t saved := by
  obtain ⟨f,b,loop,bound,done⟩ := loopBound (simulation c)
    (s:=fun p s saved => Inv c p s saved ⟨.count,c.input.peers,0,0,0⟩) rfl
  change f = (fun p s saved => Done c p s saved (adjust c.input)) at done
  subst f
  refine ⟨entryTrace c ++ b ++ exitPath.map (eventAt c),?_,?_⟩
  · have size : (entryTrace c).length ≤ 23 := by unfold entryTrace clampPath;rw [List.length_map];split <;> decide
    rw [List.length_append,List.length_append,List.length_map,show exitPath.length = 16 from rfl]
    omega
  · intro p s saved e
    obtain ⟨u,first,inv⟩ := start e
    obtain ⟨t,run,safe,live,sp,data⟩ := loop p s saved u e inv
    obtain ⟨v,last,ok⟩ := finish e live sp data
    exact ⟨v,(first.append run).append last,((staticSafe e _).join safe).join (staticSafe e exitPath),ok⟩

end Libp2p.KeepOutbound.RISCV64
