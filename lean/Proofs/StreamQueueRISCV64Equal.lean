import Proofs.StreamQueueReference
import Proofs.StreamQueueRISCV64Finish
import Proofs.StreamQueueRISCV64Unique
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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

theorem copyBound (c : Call) (a d : Word) (n : Nat) :
    (copyTrace (copyStep c) a d n).length = 6*n := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih =>
    rw [copyTrace,List.length_append,ih]
    have len : (copyStep c a d).length = 6 := rfl
    omega

theorem bound (e : Boundary c p s) : (events c).length ≤ 2640 + 6*c.q.count := by
  have heap : (allocTrace c).length ≤ 2600 := GSAlloc.RISCV64.bound (c:=c.alloc) e.valid.heap
  have attach : (attachTrace c).length = 2 := by unfold attachTrace; split <;> rfl
  have body : (bodyTrace c).length = 6*c.q.count := copyBound _ _ _ _
  unfold events middleTrace
  split
  · simp [emptyTrace,startTrace,okTrace,endTrace] <;> omega
  split <;>
    simp only [firstTrace,startTrace,saveTrace,checkTrace,inspectTrace,commitTrace,
      endTrace,okTrace,failTrace,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem unique (h : Run c s t) (g : Run c s u) : t = u := by
  obtain ⟨v,x,last⟩ := h
  obtain ⟨w,y,last'⟩ := g
  suffices v = w by
    subst w
    exact segment_unique last last' rfl
  split at x
  · rename_i emp
    rw [if_pos emp] at y
    exact segment_unique x y rfl
  · rename_i nz
    rw [if_neg nz] at y
    obtain ⟨_,_,r1,r2,r3⟩ := x
    obtain ⟨_,_,s1,s2,s3⟩ := y
    cases segment_unique r1 s1 rfl
    cases GSAlloc.RISCV64.segment_unique r2 s2 rfl
    exact segment_unique r3 s3 rfl


def Good (c : Call) (xs : List Observation) : Prop := ∀ o ∈ xs, Allowed c o

theorem Good.append {xs ys} (h : Good c xs) (g : Good c ys) : Good c (xs++ys) := by
  intro o ho
  exact (List.mem_append.mp ho).elim (h o) (g o)

theorem goodCopy (c : Call) (a d : Word) (n : Nat)
    (src : ∀ i < n, Bytes c.src c.q.count (a+word i))
    (dest : ∀ i < n, c.payload (d+word i)) :
    Good c (copyTrace (copyStep c) a d n) := by
  induction n generalizing a d with
  | zero => simp [Good,copyTrace]
  | succ n ih =>
    rw [copyTrace]
    refine Good.append ?_ (ih (a+1) (d+1)
      (fun i hi => by rw [←plusSucc]; exact src (i+1) (by omega))
      (fun i hi => by rw [←plusSucc]; exact dest (i+1) (by omega)))
    intro o ho b m data
    simp only [copyStep,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    · rw [← data.1,← data.2]
      exact .inl (.inr ⟨rfl,by simpa [word] using src 0 (by omega)⟩)
    · rw [← data.1,← data.2]
      exact .inr (.inr (.inl ⟨rfl,by simpa [word] using dest 0 (by omega)⟩))

theorem goodAttach (nz : c.q.offset ≠ 0) : Good c (attachTrace c) := by
  intro o ho a n data
  unfold attachTrace at ho
  cases tail : c.q.tail with
  | none =>
    have edge : link c.state c.q = slot c.state c.q+88 := by
      simp [link,Request.link,tail,word,slot,BitVec.ofNat_add,BitVec.add_assoc]
    simp only [tail,headTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl <;> simp [event] at data
    rw [← data.1,← data.2]
    exact .inr (.inl ⟨rfl,.inr ⟨nz,.inl edge.symm⟩⟩)
  | some z =>
    have edge : link c.state c.q = c.state+word z := by simp [link,Request.link,tail]
    simp only [tail,tailTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl <;> simp [event] at data
    rw [← data.1,← data.2]
    exact .inr (.inl ⟨rfl,.inr ⟨nz,.inl edge.symm⟩⟩)

theorem goodStart (c : Call) : Good c (startTrace c) := by
  intro o ho a n data
  simp only [startTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.stackWord]

theorem goodSave (c : Call) : Good c (saveTrace c) := by
  intro o ho a n data
  simp only [saveTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.stackWord]

theorem goodCheck (c : Call) : Good c (checkTrace c) := by
  intro o ho a n data
  simp only [checkTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.stackWord]

theorem goodInspect (c : Call) : Good c (inspectTrace c) := by
  intro o ho a n data
  simp only [inspectTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.stackWord]

theorem goodCommit (c : Call) : Good c (commitTrace c) := by
  intro o ho a n data
  simp only [commitTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.stackWord]

theorem goodOk (c : Call) : Good c (okTrace c) := by
  intro o ho a n data
  simp only [okTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;> simp [event] at data

theorem goodFail (c : Call) : Good c (failTrace c) := by
  intro o ho a n data
  simp only [failTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;> simp [event] at data

theorem goodEnd (c : Call) : Good c (endTrace c) := by
  intro o ho a n data
  simp only [endTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.stackWord]


theorem safe (e : Boundary c p s) : Safe c := by
  change Good c (events c)
  unfold events
  refine Good.append ?_ (goodEnd c)
  split
  · exact (goodStart c).append (goodOk c)
  refine Good.append (((goodStart c).append (goodSave c)).append ?_) ?_
  · intro o ho a n data
    exact .inr (.inr (.inr (GSAlloc.RISCV64.safe (c:=c.alloc) e.valid.heap o ho a n data)))
  unfold middleTrace
  refine Good.append (goodCheck c) ?_
  split
  · exact goodFail c
  rename_i nz
  have body : Good c (bodyTrace c) :=
    goodCopy _ _ _ _ (fun i hi => ⟨i,hi,rfl⟩) (fun i hi => ⟨nz,i,hi,rfl⟩)
  exact ((((goodInspect c).append (goodAttach nz)).append (goodCommit c)).append body).append (goodOk c)

theorem tracePublic : PublicTraceClaim := by
  intro c p s t bytes es d et len
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  have step : copyStep c = copyStep d := rfl
  have size : c.q.count = d.q.count := len
  simp only [events,startTrace,saveTrace,checkTrace,inspectTrace,headTrace,tailTrace,commitTrace,okTrace,
    failTrace,endTrace,emptyTrace,firstTrace,attachTrace,bodyTrace,middleTrace,step,size]
  rfl

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,ft⟩ := verified e
    exact ⟨t,run,ft,safe e⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨st,pc,_,sp,lr,eq⟩,_⟩ := verified e
    exact ⟨t,run,st,pc,sp,lr,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,GSAlloc.RISCV64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,⟨st,pc,val,sp,lr,eq⟩,_⟩ := verified e
  · exact ⟨t,run,val,correct e.valid,eq⟩
  · exact ⟨t,run,st,pc,sp,lr⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.StreamQueue.RISCV64
