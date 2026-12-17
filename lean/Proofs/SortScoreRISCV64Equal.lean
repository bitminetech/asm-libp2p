import Requirements.SortScoreRISCV64Equal
import Proofs.SortScoreRISCV64Follow
noncomputable section
namespace Libp2p.SortScore.RISCV64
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

variable {i j : Fin 66} {xs : List Peer} {k l : Nat} {v : Peer}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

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
  obtain ⟨_,_,run,pc⟩ := h
  obtain ⟨_,_,run',pc'⟩ := g
  exact segment_unique run run' pc pc'

theorem Permitted.append {xs ys : List Observation} (x : Permitted c xs) (y : Permitted c ys) :
    Permitted c (xs ++ ys) := by
  intro o h
  rcases List.mem_append.mp h with h|h
  · exact x o h
  · exact y o h


private theorem allowedCons (o : Observation) (os : List Observation) :
    Permitted c (o::os) ↔
      (∀ a n, o.data = some (a,n) → c.readable a n) ∧ Permitted c os := by
  simp [Permitted]

private theorem empty : Permitted c [] := by simp [Permitted]

private theorem safeStep {ph ph' : Phase} {tag : Tag} {ys : List Peer}
    (step : Step c.q ph xs tag ph' ys) : Permitted c (slice c c.q tag) := by
  have rd (k : Nat) (h : k < c.q.input.length) : c.readable (cell c.list k) 4 :=
    .inr ⟨rfl,k,h,rfl⟩
  have score (x : Peer) (h : x ∈ c.q.input) : c.readable (field c.table x) 8 :=
    .inl ⟨rfl,.inr ⟨x,h,rfl⟩⟩
  cases step with
  | @pick i x _ fit _ mem =>
    have a := rd i fit
    have b := score x mem
    apply Permitted.append
    · simp [phase,pickPath,allowedCons,mark,event,a,b,empty]
    · unfold newKey
      split <;> split <;> simp [phase,newPNaNPath,newNNaNPath,newPosPath,newNegPath,allowedCons,mark,event,empty]
  | first => simp [slice,phase,firstPath,allowedCons,mark,event,empty]
  | @keep i j x y _ fit _ mem _ | @shift i j x y _ fit _ mem _ =>
    have a := rd j (by omega)
    have b := score y mem
    have d := rd (j+1) fit
    apply Permitted.append
    · simp [phase,priorPath,allowedCons,mark,event,a,b,empty]
    · apply Permitted.append
      · unfold oldKey
        split <;> split <;> simp [phase,oldPNaNPath,oldNNaNPath,oldPosPath,oldNegPath,allowedCons,mark,event,empty]
      · simp [phase,shiftPath,keepPath,allowedCons,mark,event,a,d,empty]
  | @put _ j _ _ fit _ =>
    simp [slice,phase,putPath,allowedCons,mark,event,rd j fit,empty]

theorem safe {ts : List Tag} (sch : Schedule c.q ts) : Permitted c (events c c.q ts) := by
  have count : c.readable c.count 8 := .inl ⟨rfl,.inl rfl⟩
  have body {ph : Phase} {ps : List Peer} {ys : List Tag} (plan : Plan c.q ph ps ys) :
      Permitted c (ys.flatMap (slice c c.q)) := by
    induction plan with
    | done => exact empty
    | next st _ ih => exact (safeStep st).append ih
  apply Permitted.append
  · simp [phase,startPath,allowedCons,mark,event,count,empty]
  · apply Permitted.append (body sch.1)
    simp [phase,donePath,allowedCons,mark,event,empty]

theorem cost {ts : List Tag} (sch : Schedule c.q ts) :
    (events c c.q ts).length ≤ 8 + 32 * (c.q.input.length * (c.q.input.length + 3)) := by
  have small (tag : Tag) : (slice c c.q tag).length ≤ 32 := by
    cases tag <;> simp only [slice,phase,List.length_append,List.length_map,newKey,oldKey]
    all_goals (try split) <;> (try split) <;> decide
  have bound (xs : List Tag) : (xs.flatMap (slice c c.q)).length ≤ 32*xs.length := by
    induction xs with
    | nil => simp
    | cons tag xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := small tag
      omega
  have len := sch.2
  have hit := bound ts
  simp only [events,List.length_append,phase,List.length_map,startPath,donePath,
    List.length_nil,List.length_cons]
  omega


theorem execute {ts : List Tag} (e : Boundary c p s) (sch : Schedule c.q ts) :
    ∃ u, Run c p s u ∧ Segment c.base c.caller s (events c c.q ts) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧
      Output c p s u ∧ Footprint c p s u := by
  obtain ⟨t,head,h,z⟩ := startRun e
  obtain ⟨u,rest,st,pc,zero,data⟩ := follow e sch.1 h z
  have seg : Segment c.base c.caller s (events c c.q ts) u := head.append rest
  exact ⟨u,⟨ts,sch,seg,pc⟩,seg,st,pc,zero,⟨sorted c.q,data.contents,data.safe⟩,data.safe⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t e f
  obtain ⟨xs,sch⟩ := schedule c.q e.valid
  obtain ⟨x,left,one,_⟩ := execute e sch
  obtain ⟨y,right,two,_⟩ := execute f sch
  exact ⟨x,y,xs,left,right,sch,one,two⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨xs,sch⟩ := schedule c.q e.valid
    obtain ⟨_,run,seg,_,_,_,_,foot⟩ := execute e sch
    exact ⟨_,run,foot,xs,sch,seg,safe sch⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨xs,sch⟩ := schedule c.q e.valid
    obtain ⟨_,run,_,st,pc,_,m,_⟩ := execute e sch
    exact ⟨_,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨xs,sch⟩ := schedule c.q e.valid
    obtain ⟨t,run,seg,st,pc,zero,m,_⟩ := execute e sch
  · exact ⟨t,run,zero,m⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,fun _ other => unique other run,xs,sch,seg,cost sch⟩
  · exact ⟨t,run,zero,m⟩

end Libp2p.SortScore.RISCV64
