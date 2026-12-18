import Proofs.GSIDontWantRISCV64Safety
import Proofs.GSIDontWantRISCV64Complete
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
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


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}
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







theorem unique {ks : List Block} {v : Machine}
    (h : Chain c p t u ks) (g : Chain c p t v ks) : u = v := by
  induction ks generalizing t with
  | nil => rw [Chain] at h g; exact h.symm.trans g
  | cons k ks ih =>
    obtain ⟨y,a,ys⟩ := h
    obtain ⟨z,d,zs⟩ := g
    have same : y = z := by
      cases k with
      | code path => exact segment_unique a d rfl
      | transmit x => exact GSSendIds.RISCV64.unique a.2 d.2
    subst z
    exact ih ys zs

theorem bound {ks : List Block} (h : Chain c p t u ks) :
    (ks.flatMap (report c)).length ≤ (ks.map budget).sum := by
  induction ks generalizing t with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    obtain ⟨y,a,ys⟩ := h
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ (ih ys)
    cases k with
    | code path => exact Nat.le_refl _
    | transmit x => exact GSSendIds.RISCV64.bound a.1.valid a.2

theorem publicTrace : PublicTraceClaim := by
  intro c p s t es et
  obtain ⟨a,left,_,_,_,_,sx,_⟩ := verified es
  obtain ⟨b,right,_,_,_,_,tx,_⟩ := verified et
  refine ⟨a,b,left,right,?_⟩
  intro u v hu hv
  rw [unique hu left,unique hv right,sx,tx]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    refine ⟨?_,GSSendIds.RISCV64.equal⟩
    intro c p s e
    obtain ⟨t,run,_,_,_,_,_,_,foot⟩ := verified e
    exact ⟨t,run,foot,safe e⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,st,pc,sp,ra,_,mods,_⟩ := verified e
    exact ⟨t,run,st,pc,sp,ra,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,GSSendIds.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,st,pc,sp,ra,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,mods⟩
  · exact ⟨t,run,st,pc,sp,ra⟩
  · exact ⟨t,run,bound run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.GSIDontWant.RISCV64
