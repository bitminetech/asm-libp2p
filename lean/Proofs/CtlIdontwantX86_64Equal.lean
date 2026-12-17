import Requirements.CtlIdontwantX86_64Equal
import Proofs.CtlIdontwantX86_64Execution
namespace Libp2p.CtlIdontwant.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem unique (e : Boundary r b s q) (x : Run r b s t q) (y : Run r b s u q) : t = u := by
  obtain ⟨_,_,run,ret⟩ := x
  obtain ⟨_,_,run',ret'⟩ := y
  exact segment_unique run run' e.externalReturn ret ret'

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q e f ms src rings stack
  obtain ⟨xs,sch⟩ := schedule e.valid
  obtain ⟨x,left,one,_⟩ := execute e sch
  obtain ⟨y,right,two,_⟩ := execute f sch
  refine ⟨x,y,xs,left,right,sch,one,two,?_⟩
  have same (j : Nat) : event b s q j = event b t q j := by
    funext i
    simp only [event,ms,src,stack]
  have blocks : blockTrace b s q = blockTrace b t q := by
    funext l
    rw [blockTrace,blockTrace,same]
  have ph (path) (x y : Word) : phase b s q path x y = phase b t q path x y := by
    simp only [phase,ms,src,stack]
  have copies : copyTrace b s q = copyTrace b t q := by
    funext n x y
    induction n generalizing x y with
    | zero => rfl
    | succ n ih => rw [copyTrace,copyTrace,ph,ih]
  have ins : insertTrace b s q = insertTrace b t q := by
    funext o h
    simp only [insertTrace,ph,copies,rings]
  have choices : decisionTrace b s q = decisionTrace b t q := by
    funext d
    cases d <;> simp only [decisionTrace,ph,ins]
  have rounds : roundTrace b s q = roundTrace b t q := by
    funext l
    rw [roundTrace,roundTrace,blocks,choices]
  simp only [events,openTrace,ph,rounds]

theorem cost {xs : List Round} (s : Cpu) (b : Word) (sch : Schedule q xs) :
    (events b s q xs).length ≤ 20 + 830 * (q.input.length + 1) := by
  have bound (ys : List Label) : (ys.flatMap (blockTrace b s q)).length ≤ 24*ys.length := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have small : (blockTrace b s q l).length ≤ 24 := by
        rw [blockTrace,List.length_map]
        cases l.block <;> decide
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have cp (n : Nat) (x y : Word) : (copyTrace b s q n x y).length = n*7 := by
    induction n generalizing x y with
    | zero => simp [copyTrace]
    | succ n ih =>
      rw [copyTrace,List.length_append,ih]
      simp [phase,copyPath,Nat.add_mul,Nat.add_comm]
  have ins (o : Response) (head : Word) (fit : usable o) :
      (insertTrace b s q o head).length ≤ 240 := by
    have := fit.2
    simp only [insertTrace,List.length_append,cp]
    split <;> simp only [phase,List.length_map,List.length_append,List.length_nil,List.length_cons,noSlotPath,fullPath,countedPath,checkPath,initPath,absentPath,pickPath,spendPath,sizePath,choosePath,wrapPath,movePath,stampPath,copyPath,testPath,reloadPath,exitPath] <;> omega
  have dec (d : Decision) : (decisionTrace b s q d).length ≤ 278 := by
    cases d with
    | absent => simp [decisionTrace,phase,absentPath]
    | skip => simp [decisionTrace,phase,absentPath,pickPath,reloadPath]
    | take o h stop =>
      have small : (if usable o then insertTrace b s q o h else []).length ≤ 240 := by
        split
        · exact ins o h (by assumption)
        simp
      cases stop <;> simp only [decisionTrace,Bool.false_eq_true,↓reduceIte,phase,List.length_map,List.length_append,List.length_nil,List.length_cons,noSlotPath,fullPath,countedPath,checkPath,initPath,absentPath,pickPath,spendPath,sizePath,choosePath,wrapPath,movePath,stampPath,copyPath,testPath,reloadPath,exitPath] <;> omega
  have small (ls : List Label) (d : Decision) (h : ls.length ≤ 23) :
      (roundTrace b s q ⟨ls,d⟩).length ≤ 830 := by
    have := bound ls
    have := dec d
    simp only [roundTrace,List.length_append]
    omega
  have total {n f left head ys os} (p : Search q n f left head ys os) :
      (ys.flatMap (roundTrace b s q)).length ≤ 830 * ys.length := by
    induction p with
    | @done _ _ ls _ _ _ _ _ h _ =>
      simpa using small ls .absent h
    | @last _ _ ls _ o _ head _ h _ _ _ _ =>
      simpa using small ls (.take o head true) h
    | @skip _ _ ls _ _ _ _ _ _ _ h _ _ _ _ ih =>
      have := small ls .skip h
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
    | @more _ _ ls _ o _ head _ _ _ h _ _ _ _ _ _ ih =>
      have := small ls (.take o head false) h
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have rounds : (xs.flatMap (roundTrace b s q)).length ≤ 830 * (q.input.length + 1) := by
    unfold Schedule at sch
    split at sch
    · exact Nat.le_trans (total sch.1) (Nat.mul_le_mul_left _ sch.2)
    subst xs
    simp
  have start : (openTrace b s q).length ≤ 18 := by
    unfold openTrace
    split <;> (try split) <;> (try split) <;> simp only [phase,List.length_map,List.length_append,List.length_nil,List.length_cons,noSlotPath,fullPath,countedPath,checkPath,initPath,absentPath,pickPath,spendPath,sizePath,choosePath,wrapPath,movePath,stampPath,copyPath,testPath,reloadPath,exitPath] <;> decide
  simp only [events,List.length_append,phase,List.length_map,exitPath,List.length_cons,List.length_nil]
  omega

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨_,run,_,_,_,_,foot⟩ := execute e sch
    exact ⟨_,run,foot⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨_,run,_,abi,_,m,_⟩ := execute e sch
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨t,run,seg,abi,zero,m,_⟩ := execute e sch
  · exact ⟨t,run,zero,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,fun _ other => unique e other run,xs,sch,seg,cost s b sch⟩
  · exact ⟨t,run,zero,m⟩

end Libp2p.CtlIdontwant.X86_64
