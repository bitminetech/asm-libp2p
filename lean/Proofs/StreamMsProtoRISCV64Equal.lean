import Proofs.StreamMsProtoRISCV64Unique
import Proofs.StreamMsProtoRISCV64Finish
noncomputable section
namespace Libp2p.StreamMsProto.RISCV64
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

open StreamQueue (Bytes Clear)

theorem args (e : Boundary c p s) :
    (∃ x, EncodeArgs c p s x) ∧ ∃ z, QueueArgs c p s z := by
  obtain ⟨x,_,fx,hx⟩ := first e
  obtain ⟨_,_,hy⟩ := encoder e fx hx
  obtain ⟨z,_,_,_,_,hz⟩ := middle e hy
  exact ⟨⟨x,hx⟩,z,hz⟩

theorem bound (e : Boundary c p s) :
    steps c ≤ 2700 + 7*c.q.bytes.length + 6*c.q.frame.length := by
  obtain ⟨⟨x,hx⟩,z,hz⟩ := args e
  obtain ⟨_,_,m,_⟩ := (show MsProtoPut.RISCV64.TerminationClaim from
    MsProtoPut.RISCV64.equal.termination) _ _ _ _ _ _ _ _ (e.encode x hx)
  have n := StreamQueue.RISCV64.bound (e.enqueue z hz)
  change (encodeTrace c).length ≤ 7*c.q.bytes.length + 21 at m
  change _ ≤ 2640 + 6*c.q.frame.length at n
  simp only [steps,firstTrace,middleTrace,endTrace,List.length_cons,List.length_nil]
  omega

theorem unique (h : Run c s t) (g : Run c s u) : t = u := by
  obtain ⟨x,y,z,w,p,a,d,f,l⟩ := h
  obtain ⟨x',y',z',w',p',a',d',f',l'⟩ := g
  cases segment_unique p p' rfl
  cases encoderUnique a a'
  cases segment_unique d d' rfl
  cases StreamQueue.RISCV64.unique f f'
  exact segment_unique l l' rfl

theorem goodFirst (c : Call) : Good c (firstTrace c) := by
  intro o ho a n data
  simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.writable]

theorem goodMiddle (c : Call) : Good c (middleTrace c) := by
  intro o ho a n data
  simp only [middleTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.writable]

theorem goodEnd (c : Call) : Good c (endTrace c) := by
  intro o ho a n data
  simp only [endTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.writable]

theorem safe (e : Boundary c p s) : Safe c := by
  obtain ⟨⟨x,hx⟩,z,hz⟩ := args e
  obtain ⟨_,_,_,access⟩ := (show MsProtoPut.RISCV64.MemoryClaim from
    MsProtoPut.RISCV64.equal.memorySafety) _ _ _ _ _ _ _ _ (e.encode x hx)
  exact ⟨goodFirst c,access,goodMiddle c,StreamQueue.RISCV64.safe (e.enqueue z hz),goodEnd c⟩

theorem tracePublic : PublicTraceClaim := by
  intro c p s t bytes es d et len
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  obtain ⟨⟨x,hx⟩,z,hz⟩ := args es
  obtain ⟨⟨x',hx'⟩,z',hz'⟩ := args et
  have size : c.q.slice.count = d.q.slice.count := len
  have count : c.q.frame.length = d.q.frame.length := by
    unfold Request.frame
    rw [(MsProtoPut.bounds es.valid.slice).1,(MsProtoPut.bounds et.valid.slice).1]
    simp only [MsProtoPut.Request.total,MsProtoPut.Request.width,MsProtoPut.Request.short,
      MsProtoPut.Request.length,size]
    rfl
  obtain ⟨_,_,l,r,enc⟩ := (show MsProtoPut.RISCV64.PublicTraceClaim from
    MsProtoPut.RISCV64.equal.publicTrace) _ _ _ _ _ _ _ _ _ d.q.slice
      (es.encode x hx) (et.encode x' hx') ⟨rfl,len⟩
  have he : encodeTrace c = encodeTrace d := enc _ _ l r
  obtain ⟨_,_,_,_,hq⟩ := StreamQueue.RISCV64.tracePublic c.queue p z z' d.q.frame
    (es.enqueue z hz) (et.enqueue z' hz') count
  refine ⟨_,_,left,right,?_⟩
  rw [events,events,he,hq]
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
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,MsProtoPut.RISCV64.equal.timing,StreamQueue.RISCV64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,⟨st,pc,val,sp,lr,eq⟩,_⟩ := verified e
  · exact ⟨t,run,val,correct e.valid,eq⟩
  · exact ⟨t,run,st,pc,sp,lr⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.StreamMsProto.RISCV64
