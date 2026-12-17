import Proofs.StreamRemoteFinRISCV64Equal
import Proofs.StreamKillRISCV64Equal
import Requirements.MuxEndFrameRISCV64Equal
import Proofs.MuxEndFrameRISCV64Restore
noncomputable section
namespace Libp2p.MuxEndFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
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




theorem unique (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨x,y,a,d,f⟩ := h
  obtain ⟨x',y',a',d',f'⟩ := g
  cases segment_unique a a' rfl
  have same : y = y' := by
    by_cases hit : matched c.q
    · rw [if_pos hit] at d d'
      exact StreamKill.RISCV64.unique d.2 d'.2
    rw [if_neg hit] at d d'
    by_cases h : finish c.q
    · rw [if_pos h] at d d'
      exact StreamRemoteFin.RISCV64.segment_unique d.2 d'.2 rfl
    rw [if_neg h] at d d'
    exact d.symm.trans d'
  cases same
  exact segment_unique f f' rfl

theorem bound (run : Run c p s t) : cost c ≤ 2100 + 942*c.q.kill.reset.nodes.length := by
  obtain ⟨_,_,_,sub,_⟩ := run
  have short : (route c).length ≤ 30 := by
    unfold route
    repeat' first | split | exact Nat.le_of_ble_eq_true rfl
  have cont : (resume c).length ≤ 1 := by unfold resume; split <;> simp
  simp only [cost,show (epilogue c).length = 4 from rfl]
  by_cases hit : matched c.q
  · rw [if_pos hit] at sub ⊢
    have len : StreamKill.RISCV64.cost c.inner ≤ 2050 + 942*c.q.kill.reset.nodes.length :=
      StreamKill.RISCV64.bound sub.2
    omega

  rw [if_neg hit]
  have := StreamRemoteFin.RISCV64.bound c.remote
  split <;> omega

theorem pathDeadSafe (c : Call) : Permitted c (pathDead c) := by
  intro o ho a n data
  simp only [pathDead,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,Call.output,true_and,true_or,or_true]

theorem pathResetSafe (c : Call) (live : c.q.live ≠ 0) : Permitted c (pathReset c) := by
  intro o ho a n data
  simp only [pathReset,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,Call.output,true_and,true_or,or_true,live,ne_eq,not_false_eq_true]

theorem pathPlainSafe (c : Call) (live : c.q.live ≠ 0) : Permitted c (pathPlain c) := by
  intro o ho a n data
  simp only [pathPlain,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,Call.output,true_and,true_or,or_true,live,ne_eq,not_false_eq_true]

theorem pathFinSafe (c : Call) (live : c.q.live ≠ 0) (hf : finish c.q) : Permitted c (pathFin c) := by
  intro o ho a n data
  simp only [pathFin,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,Call.output,true_and,true_or,or_true,hf,live,ne_eq,not_false_eq_true]

theorem epilogueSafe (c : Call) : Permitted c (epilogue c) := by
  intro o ho a n data
  simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,Call.output,true_and,true_or,or_true]



theorem returnSafe (c : Call) : Permitted c (resume c ++ epilogue c) := by
  intro o ho a n data
  rcases List.mem_append.mp ho with h|h
  · unfold resume at h
    split at h <;> simp at h
    subst o
    contradiction
  exact epilogueSafe c o h a n data

theorem routeSafe (c : Call) : Permitted c (route c) := by
  unfold route
  split
  · exact pathDeadSafe c
  rename_i live
  split
  · exact pathResetSafe c live
  rename_i rst
  split
  · exact pathPlainSafe c live
  exact pathFinSafe c live ⟨live,by simpa using rst,by assumption⟩

private theorem execute_jump (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + 8 = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL 8 (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (8 : BitVec 21) = 8 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump19 (e : Boundary c p s) (l : Live c p s t 19) :
    (executeScalar (siteAt 19).scalar).run (prepared c.base 19 t) = .ok (.Retire_Success ())
      (put (prepared c.base 19 t) .nextPC (sitePC c.base 21)) := by
  have cur : (prepared c.base 19 t).regs.get? .PC = some (sitePC c.base 19) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 19 + 8 = sitePC c.base 21 := by
    change c.base + 76#64 + 8#64 = c.base + 84#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 84 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


theorem afterFin (e : Boundary c p s) (h : finish c.q) (l : Live c p s t 19)
    (sp : t.regs.get? .x2 = some c.frame) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (resume c ++ epilogue c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  obtain ⟨edge,next⟩ := l.taken (j:=21) e (jump19 e l)
  obtain ⟨u,seg,post⟩ := restore e next
    ((redirected _ _ _ _ _ (by decide) (by decide)).trans sp) link
  rw [resume,if_pos h]
  exact ⟨u,edge.recorded rfl seg,post⟩

end Libp2p.MuxEndFrame.RISCV64
