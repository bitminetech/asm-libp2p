import Requirements.CandidatesRISCV64Equal
import Proofs.CandidatesRISCV64Cost
import Proofs.CandidatesRISCV64Done
noncomputable section
namespace Libp2p.Candidates.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {xs : List Index} {k l : Nat} {v : Index}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat}

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (ht : t.regs.get? .PC = some stop) (hu : u.regs.get? .PC = some stop) : t = u := by
  induction h generalizing u ys with
  | done =>
    cases g with
    | done => rfl
    | next _ away => exact False.elim (away ht)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => exact False.elim (beforeReturn hu)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' ht hu





theorem unique (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨_,run,pc⟩ := h
  obtain ⟨_,run',pc'⟩ := g
  exact segment_unique run run' pc pc'

theorem Permitted.append {xs ys : List Observation} (x : Permitted c xs) (y : Permitted c ys) :
    Permitted c (xs ++ ys) := by
  intro o h
  rcases List.mem_append.mp h with h|h
  · exact x o h
  · exact y o h


private theorem allowedCons (o : Observation) (os : List Observation) :
    Permitted c (o::os) ↔
      (∀ a n, o.data = some (a,n) → c.readable a n ∨ (n = 4 ∧ c.writable a)) ∧ Permitted c os := by
  simp [Permitted]

private theorem empty : Permitted c [] := by simp [Permitted]

private theorem safePhase (c : Call) (hi : i < c.q.count) (hj : j < c.q.count)
    (path : List (Fin 80)) : Permitted c (phase c i j path) := by
  intro o h a n eq
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  unfold mark at eq
  dsimp only [event] at eq
  split at eq <;> cases eq
  · exact .inl .count
  · exact .inl (.state hi)
  · exact .inl (.flags hi)
  · exact .inl (.stream hi)
  · exact .inl .need
  · exact .inl (.membership hi)
  · exact .inl .need
  · exact .inl .refuse
  · exact .inl (.backoff hi)
  · exact .inl .now
  · exact .inl (.score hi)
  · exact .inl .floor
  · exact .inr ⟨rfl,j,hj,rfl⟩
  · exact .inl .stride
  · exact .inl .count

theorem safe (c : Call) : Permitted c (events c) := by
  have readCount : c.readable c.count 8 := .count
  have readStride : c.readable (c.count + 8#64) 8 := .stride
  have next (i j : Nat) : Permitted c (phase c i j nextPath) := by
    simp [phase,nextPath,allowedCons,mark,event,readStride,empty]
  have body (i : Nat) (le : i ≤ c.q.count) : Permitted c (rounds c i) := by
    induction i with
    | zero => simp [rounds,phase,startPath,allowedCons,mark,event,empty]
    | succ i ih =>
      have hi : i < c.q.count := le
      have hj := Nat.lt_of_le_of_lt (selected_bound c.q i) hi
      rw [rounds]
      apply Permitted.append (ih (Nat.le_of_lt hi))
      unfold visit
      dsimp only
      apply Permitted.append (safePhase c hi hj _)
      apply Permitted.append (safePhase c hi hj _)
      split
      · exact (safePhase c hi hj _).append (next _ _)
      · exact next _ _
  apply Permitted.append (body _ (Nat.le_refl _))
  simp [phase,checkPath,finishPath,allowedCons,mark,event,readCount,empty]

theorem execute (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Segment c.base c.caller s (events c) t ∧ Stable p s t ∧
      t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧
      Output c p s t ∧ Footprint c p s t := by
  obtain ⟨v,head,h,d⟩ := scan e (Nat.le_refl c.q.count)
  obtain ⟨u,check,hu,du⟩ := checkOther e h d (by simp [BitVec.lt_def])
  obtain ⟨t,tail,⟨st,pc,zero⟩,ft,items,count⟩ := doneRun e hu du
  have run : Segment c.base c.caller s (events c) t := head.append (check.append tail)
  exact ⟨t,⟨_,run,pc⟩,run,st,pc,zero,⟨count,items,ft⟩,ft⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t e f
  obtain ⟨x,left,one,_⟩ := execute e
  obtain ⟨y,right,two,_⟩ := execute f
  exact ⟨x,y,left,right,one,two⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,seg,_,_,_,_,foot⟩ := execute e
    exact ⟨_,run,foot,seg,safe c⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,_,st,pc,_,m,_⟩ := execute e
    exact ⟨_,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,seg,st,pc,zero,m,_⟩ := execute e
  · exact ⟨t,run,zero,m⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,fun _ other => unique other run,seg,cost c⟩
  · exact ⟨t,run,zero,m⟩

end Libp2p.Candidates.RISCV64
