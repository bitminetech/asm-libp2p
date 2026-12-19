import Proofs.OnUnsubscribeRISCV64WalkLaunch
import Proofs.OnUnsubscribeRISCV64WalkExhaust
import Proofs.OnUnsubscribeRISCV64WalkUnused
import Proofs.OnUnsubscribeRISCV64WalkDifferent
import Proofs.OnUnsubscribeRISCV64WalkInspect
import Proofs.OnUnsubscribeRISCV64WalkMatch
import Proofs.OnUnsubscribeRISCV64WalkMismatch
import Proofs.OnUnsubscribeRISCV64WalkEndName
import Proofs.OnUnsubscribeRISCV64WalkSkip
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem bytesEqual (e : Boundary c p s) (used : (c.a.q.topic i).used ≠ 0#64) (hi : i < c.a.q.count)
    (sz : (c.a.q.topic i).name.length = c.a.q.name.length)
    (h : Comparing c p s t i j)
    (pref : EqualPrefix c.a.q i j) (left : Nat) (limit : j + left = c.a.q.name.length) :
    ∃ u, Segment c.base c.caller t (compareEvents c i left j) u ∧
      Tracking c p s u i (if (c.a.q.topic i).name = c.a.q.name then c.base+116 else c.base+100) := by
  induction left generalizing j t with
  | zero =>
    have last : j = c.a.q.name.length := by omega
    rw [last] at pref
    rw [if_pos (sameName sz pref),compareEvents]
    exact takeEndName e h last
  | succ left ih =>
    have lt : j < c.a.q.name.length := by omega
    rw [compareEvents]
    by_cases eq : inputByte c.a.q j = rowByte c.a.q i j
    · rw [if_pos eq]
      obtain ⟨v,run,nextState⟩ := takeMatch e h hi used sz lt eq
      obtain ⟨u,rest,out⟩ := ih nextState (pref.step eq) (by omega)
      exact ⟨u,by simpa only [List.append_assoc] using run.append rest,out⟩
    · rw [if_neg eq,List.append_nil,if_neg (differentName eq)]
      exact takeMismatch e h hi used sz lt eq

theorem checkRow (e : Boundary c p s) (hi : i < c.a.q.count)
    (h : Tracking c p s t i (c.base+40)) :
    ∃ u, Segment c.base c.caller t (rowEvents c i) u ∧
      Tracking c p s u i (if hit c.a.q i then c.base+116 else c.base+100) := by
  unfold rowEvents
  by_cases used : (c.a.q.topic i).used = 0
  · have miss : ¬hit c.a.q i := fun b => b.1 used
    rw [if_pos used,List.append_nil,if_neg miss]
    exact takeUnused e h hi used
  rw [if_neg used]
  by_cases sz : (c.a.q.topic i).name.length = c.a.q.name.length
  · rw [if_pos sz]
    obtain ⟨v,run,start⟩ := takeInspect e h hi used sz
    have empty : EqualPrefix c.a.q i 0 := by intro k hk;omega
    obtain ⟨u,rest,out⟩ := bytesEqual e used hi sz start empty _ (Nat.zero_add _)
    refine ⟨u,by simpa only [List.append_assoc] using run.append rest,?_⟩
    simpa only [hit,used,ne_eq,not_false_eq_true,true_and] using out
  · have miss : ¬hit c.a.q i := fun b =>
      sz (congrArg List.length b.2)
    rw [if_neg sz,List.append_nil,if_neg miss]
    exact takeDifferent e h hi used sz

theorem walk (e : Boundary c p s) (left : Nat) (cnt : i+left = c.a.q.count)
    (h : Tracking c p s t i (c.base+40)) :
    ∃ u, Segment c.base c.caller t (walkEvents c left i) u ∧
      LocatedRow c p s u (lookup c.a.q left i) := by
  induction left generalizing i t with
  | zero =>
    obtain ⟨u,run,out⟩ := takeExhaust e h (by omega)
    rw [walkEvents,lookup]
    exact ⟨u,run,⟨out,by intro j bad;cases bad⟩⟩
  | succ left ih =>
    have hi : i < c.a.q.count := by omega
    obtain ⟨v,run,out⟩ := checkRow e hi h
    rw [walkEvents,lookup]
    by_cases found : hit c.a.q i
    · rw [if_pos found] at out
      rw [if_pos found,if_pos found,List.append_nil]
      exact ⟨v,run,⟨out.toLooking,by intro j eq; cases eq;exact ⟨out.cell,out.topic⟩⟩⟩
    · rw [if_neg found] at out
      rw [if_neg found,if_neg found]
      obtain ⟨w,skip,cont⟩ := takeSkip e out hi
      obtain ⟨u,rest,final⟩ := ih (by omega) cont
      exact ⟨u,run.append (skip.append rest),final⟩

theorem search (e : Boundary c p s) (h : Starting c p s t) :
    ∃ u, Segment c.base c.caller t (lookupEvents c) u ∧ LocatedRow c p s u (OnUnsubscribe.target c.a.q) := by
  obtain ⟨v,run,initial⟩ := takeLaunch e h
  obtain ⟨u,rest,out⟩ := walk e _ (Nat.zero_add _) initial
  exact ⟨u,run.append rest,out⟩

end Libp2p.OnUnsubscribe.RISCV64
