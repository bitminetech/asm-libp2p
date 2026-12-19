import Proofs.CtlPruneX86_64WalkReject
import Proofs.CtlPruneX86_64WalkLaunch
import Proofs.CtlPruneX86_64WalkExhaust
import Proofs.CtlPruneX86_64WalkUnused
import Proofs.CtlPruneX86_64WalkDifferent
import Proofs.CtlPruneX86_64WalkInspect
import Proofs.CtlPruneX86_64WalkMatch
import Proofs.CtlPruneX86_64WalkMismatch
import Proofs.CtlPruneX86_64WalkEndName
import Proofs.CtlPruneX86_64WalkSkip

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i j : Nat}

theorem bytesEqual (e : Boundary rights c s) (valid : usable c.a.q) (hi : i < c.a.q.count)
    (sz : (c.a.q.row i).name.length = (fields c.a.q).size.toNat)
    (h : Comparing c s t pos i j)
    (pref : EqualPrefix c.a.q i j) (left : Nat) (limit : j + left = (fields c.a.q).size.toNat) :
    ∃ u, Segment rights c.base t (compareEvents c i left j) u ∧
      Tracking c s u pos i (if (c.a.q.row i).name = name c.a.q then c.base+377 else c.base+360) := by
  induction left generalizing j t with
  | zero =>
    have last : j = (fields c.a.q).size.toNat := by omega
    rw [last] at pref
    rw [if_pos (sameName e.geometry.input valid sz pref),compareEvents]
    exact takeEndName e h last
  | succ left ih =>
    have lt : j < (fields c.a.q).size.toNat := by omega
    rw [compareEvents]
    by_cases eq : inputByte c.a.q j = rowByte c.a.q i j
    · rw [if_pos eq]
      obtain ⟨v,run,nextState⟩ := takeMatch e h hi valid sz lt eq
      obtain ⟨u,rest,out⟩ := ih nextState (pref.step eq) (by omega)
      exact ⟨u,by simpa only [List.append_assoc] using run.append rest,out⟩
    · rw [if_neg eq,List.append_nil,if_neg (differentName lt eq)]
      exact takeMismatch e h hi valid sz lt eq

theorem checkRow (e : Boundary rights c s) (valid : usable c.a.q) (hi : i < c.a.q.count)
    (h : Tracking c s t pos i (c.base+302)) :
    ∃ u, Segment rights c.base t (rowEvents c i) u ∧
      Tracking c s u pos i (if hit c.a.q i then c.base+377 else c.base+360) := by
  unfold rowEvents
  by_cases used : (c.a.q.row i).mesh.departure.used = 0
  · have miss : ¬hit c.a.q i := fun b => b.1 used
    rw [if_pos used,List.append_nil,if_neg miss]
    exact takeUnused e h hi used
  rw [if_neg used]
  by_cases sz : (c.a.q.row i).name.length = (fields c.a.q).size.toNat
  · rw [if_pos sz]
    obtain ⟨v,run,start⟩ := takeInspect e h hi used sz
    have empty : EqualPrefix c.a.q i 0 := by intro k hk;omega
    obtain ⟨u,rest,out⟩ := bytesEqual e valid hi sz start empty _ (Nat.zero_add _)
    refine ⟨u,by simpa only [List.append_assoc] using run.append rest,?_⟩
    simpa only [hit,used,ne_eq,not_false_eq_true,true_and] using out
  · have miss : ¬hit c.a.q i := fun b =>
      sz ((congrArg List.length b.2).trans (nameLength e.geometry.input valid))
    rw [if_neg sz,List.append_nil,if_neg miss]
    exact takeDifferent e h hi used sz

theorem walk (e : Boundary rights c s) (valid : usable c.a.q) (left : Nat) (cnt : i+left = c.a.q.count)
    (h : Tracking c s t pos i (c.base+302)) :
    ∃ u, Segment rights c.base t (walkEvents c left i) u ∧
      LocatedRow c s u pos (lookup c.a.q left i) := by
  induction left generalizing i t with
  | zero =>
    obtain ⟨u,run,out⟩ := takeExhaust e h (by omega)
    rw [walkEvents,lookup]
    exact ⟨u,run,⟨out,by intro j bad;cases bad⟩⟩
  | succ left ih =>
    have hi : i < c.a.q.count := by omega
    obtain ⟨v,run,out⟩ := checkRow e valid hi h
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

theorem search (e : Boundary rights c s) (h : Parsed c s t pos (fields c.a.q)) :
    ∃ u, Segment rights c.base t (lookupEvents c) u ∧ LocatedRow c s u pos (CtlPrune.target c.a.q) := by
  have start : Looking c s t pos (c.base+260) := ⟨h.toAt,h.fresh⟩
  rw [lookupEvents,CtlPrune.target]
  by_cases valid : usable c.a.q
  · rw [if_pos valid,if_pos valid]
    obtain ⟨v,run,initial⟩ := takeLaunch e start valid
    obtain ⟨u,rest,out⟩ := walk e valid _ (Nat.zero_add _) initial
    exact ⟨u,by simpa only [List.append_assoc] using run.append rest,out⟩
  · rw [if_neg valid,if_neg valid,List.append_nil]
    obtain ⟨u,run,out⟩ := takeReject e start valid
    exact ⟨u,run,⟨out,by intro j bad;cases bad⟩⟩

end Libp2p.CtlPrune.X86_64
