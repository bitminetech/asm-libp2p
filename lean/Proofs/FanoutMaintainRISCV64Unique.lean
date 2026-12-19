import Proofs.FanoutMaintainRISCV64Restore
import Requirements.FanoutMaintainRISCV64Execution
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem layout (i : Fin 104) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 104, a = siteAt i := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp inText
  exact ⟨⟨i,h⟩,rfl⟩

theorem cancelAdd {a b d : Word} (h : a + b = a + d) : b = d := by bv_omega

theorem distinct {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites) (base : Word)
    (eq : some (base + word a.offset) = some (base + word b.offset)) : a = b := by
  obtain ⟨i,rfl⟩ := locate ha
  obtain ⟨j,rfl⟩ := locate hb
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



theorem scanUnique {k : Word} {q : Candidates.Request}
    (a : ScanRun c p k q s t) (b : ScanRun c p k q s u) : t = u :=
  Candidates.RISCV64.unique a.ran b.ran

theorem drawUnique (a : DrawRun c s t) (b : DrawRun c s u) : t = u := by
  obtain ⟨_,one⟩ := a.ran
  obtain ⟨_,two⟩ := b.ran
  exact (one.unique two).2

theorem fillUnique {d f : Checkpoints} (a : Fill p c d) (b : Fill p c f)
    (enter : d.entered = f.entered) : d.ready = f.ready := by
  unfold Fill at a b
  by_cases empty : (retained c.a.q).length < goal c.a.q
  · rw [if_pos empty] at a b
    obtain ⟨choose,scan,setup,draw,start,loop,exit⟩ := a
    obtain ⟨choose',scan',setup',draw',start',loop',exit'⟩ := b
    rw [enter] at choose
    rw [segment_unique choose choose' rfl] at scan
    rw [scanUnique scan scan'] at setup
    rw [segment_unique setup setup' rfl] at draw
    rw [drawUnique draw draw'] at start
    rw [segment_unique start start' rfl] at loop
    rw [segment_unique loop loop' rfl] at exit
    exact segment_unique exit exit' rfl
  · rw [if_neg empty] at a b
    exact a.trans (enter.trans b.symm)

theorem filterUnique {d f : Checkpoints} (a : Filter p c d) (b : Filter p c f)
    (hit : d.tested = f.tested) : d.filtered = f.filtered := by
  unfold Filter at a b
  by_cases old : expired c.a.q
  · rw [if_pos old] at a b
    rw [hit] at a
    exact segment_unique a b rfl
  · rw [if_neg old] at a b
    obtain ⟨start,scan⟩ := a
    rw [hit] at start
    rw [segment_unique start b.1 rfl] at scan
    exact scanUnique scan b.2

theorem Execution.unique {d f : Checkpoints} (a : Execution p c s d t) (b : Execution p c s f u) :
    t = u := by
  obtain ⟨lead,filter,reset,fill,ret⟩ := a
  obtain ⟨lead',filter',reset',fill',ret'⟩ := b
  rw [filterUnique filter filter' (segment_unique lead lead' rfl)] at reset
  rw [fillUnique fill fill' (segment_unique reset reset' rfl)] at ret
  exact segment_unique ret ret' rfl

end Libp2p.FanoutMaintain.RISCV64
