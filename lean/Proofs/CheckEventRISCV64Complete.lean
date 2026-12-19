import Proofs.CheckEventRISCV64Simulation
import Proofs.CheckEventRISCV64Invoke
import Proofs.CheckEventRISCV64Restore

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {x : Machine} {xs ys : List Gate}

theorem layout (i : Fin 287) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

theorem location {a : Site} (inText : a ∈ sites) : ∃ i : Fin 287, a = siteAt i := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp inText
  exact ⟨⟨i,h⟩,rfl⟩

theorem cancelAdd {a b d : Word} (h : a + b = a + d) : b = d := (BitVec.add_right_inj a).mp h

theorem distinct {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites) (base : Word)
    (eq : some (base + word a.offset) = some (base + word b.offset)) : a = b := by
  obtain ⟨i,rfl⟩ := location ha
  obtain ⟨j,rfl⟩ := location hb
  rw [layout,layout] at eq
  have hx := cancelAdd (Option.some.inj eq)
  have n := congrArg BitVec.toNat hx
  simp only [word,BitVec.toNat_ofNat] at n
  exact congrArg siteAt (Fin.ext (by omega))


theorem segment_unique {base stop : Word} {xs ys : List Observation}
    (one : Segment base stop s xs t) (two : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction one generalizing u ys with
  | done => cases two <;> simp_all
  | next a _ inside pc _ _ retire _ ih =>
    cases two with
    | done => simp at len
    | next b _ inside' pc' _ _ retire' rest =>
      cases distinct inside inside' _ (pc.symm.trans pc')
      cases (EStateM.Result.ok.inj (retire.symm.trans retire')).2
      exact ih rest (Nat.succ.inj len)





theorem close (e : Entry c p s) (h : AtGate c p s x t (finish (validate c.a.q)))
    (seen : Seen c.a.q (finish (validate c.a.q))) :
    ∃ u, Ending c p t u (validate c.a.q) ∧ Ready c p s x u (status c.a.q) := by
  unfold status
  cases result : validate c.a.q <;> rw [result] at h seen
  case accept => exact accept e.1 h
  case reject => exact invalid e.1 h
  case checkAddress =>
    obtain ⟨y,first,sent⟩ := delegate e.1 h
    obtain ⟨u,child,ready⟩ := invoke e.1 e.2 sent ((route _).2 result) seen
    exact ⟨u,⟨y,first,child⟩,ready⟩

theorem verified (e : Entry c p s) :
    ∃ xs u, Execution c p s xs u ∧ Good c p s u := by
  obtain ⟨xs,walk,_⟩ := (route c.a.q).1
  obtain ⟨x,setup,start,fr⟩ := enter e.1
  obtain ⟨t,body,atEnd⟩ := realize e.1 walk ⟨[],.done _⟩ start
  obtain ⟨z,closing,ready⟩ := close e atEnd ⟨xs,walk⟩
  obtain ⟨u,cleanup,abi,value,same⟩ := restore e.1 fr ready
  exact ⟨xs,u,⟨walk,x,t,z,setup,body,closing,cleanup⟩,value,abi,same⟩

theorem Ending.unique {v : Verdict} (h : Ending c p s t v) (k : Ending c p s u v) :
    t = u := by
  cases v
  case accept => exact segment_unique h k rfl
  case reject => exact segment_unique h k rfl
  case checkAddress =>
    obtain ⟨y,b,call⟩ := h
    obtain ⟨y',b',call'⟩ := k
    cases segment_unique b b' rfl
    exact call.unique call'

theorem Execution.unique (h : Execution c p s xs t) (k : Execution c p s ys u) : t = u := by
  obtain ⟨a,x,m,z,p,b,l,r1⟩ := h
  obtain ⟨a',x',m',z',p',b',l',r2⟩ := k
  cases a.unique (halt _ _) a'
  cases segment_unique p p' rfl
  cases segment_unique b b' rfl
  cases l.unique l'
  exact segment_unique r1 r2 rfl

theorem bounded (h : Execution c p s xs t) : Bounded c xs := by
  obtain ⟨ys,w,limit⟩ := (route c.a.q).1
  cases h.1.unique (halt _ _) w
  have body := traceBound c xs
  have first : (setupEvents c).length ≤ 2 := by exact Nat.le_of_ble_eq_true rfl
  have last : (cleanupEvents c).length ≤ 3 := by exact Nat.le_of_ble_eq_true rfl
  have cost : closingCost c (validate c.a.q) ≤ 12 := by
    cases validate c.a.q <;> exact Nat.le_of_ble_eq_true rfl
  unfold Bounded
  omega

end Libp2p.CheckEvent.RISCV64
