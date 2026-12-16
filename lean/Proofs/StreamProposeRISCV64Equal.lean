import Proofs.StreamProposeRISCV64Unique
import Proofs.StreamProposeRISCV64Finish
noncomputable section
namespace Libp2p.StreamPropose.RISCV64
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

theorem gossipEntry (e : Boundary c p s) (side : c.q.proposals = 0) :
    SelectorSafe c ∧ ∃ z, StreamMsOut.RISCV64.Boundary c.gossip p z := by
  obtain ⟨_,_,h⟩ := first e
  obtain ⟨_,_,fx,hx⟩ := selectFirst e side h
  obtain ⟨_,_,hy,safe⟩ := encoder e side fx hx
  obtain ⟨z,_,_,hz⟩ := middle e hy
  exact ⟨safe,z,e.gossip side z hz⟩

theorem appEntry (e : Boundary c p s) (side : c.q.proposals ≠ 0) :
    ∃ z, StreamMsProto.RISCV64.Boundary c.app p z := by
  obtain ⟨_,_,h⟩ := first e
  obtain ⟨z,_,_,hz⟩ := appFirst e side h
  exact ⟨z,e.app side z hz⟩

theorem bound (e : Boundary c p s) : steps c ≤ 4700 := by
  unfold steps
  split
  · rename_i side
    obtain ⟨_,_,g⟩ := gossipEntry e side
    have size : c.gossip.q.bytes.length ≤ 134 := g.valid.slice.size
    have len := (StreamMsOut.correct g.valid).2.1
    have b := StreamMsOut.RISCV64.bound g
    have l : (selectorTrace c).length = 18 := rfl
    simp only [firstTrace,endTrace,selectTrace,middleTrace,jumpTrace,List.length_cons,List.length_nil,l]
    omega
  · rename_i side
    obtain ⟨_,g⟩ := appEntry e side
    have size : c.app.q.bytes.length ≤ 128 := g.valid.slice.size
    have len := (StreamMsProto.correct g.valid).2.1
    have b := StreamMsProto.RISCV64.bound g
    simp only [firstTrace,endTrace,appTrace,List.length_cons,List.length_nil]
    omega

theorem unique (h : Run c s t) (g : Run c s u) : t = u := by
  obtain ⟨x,y,p,d,f⟩ := h
  obtain ⟨x',y',p',d',f'⟩ := g
  cases segment_unique p p' rfl
  have eq : y = y' := by
    unfold Path at d d'
    split at d
    · rename_i side
      rw [if_pos side] at d'
      obtain ⟨_,_,_,_,a,b,l,r,j⟩ := d
      obtain ⟨_,_,_,_,a',b',l',r',j'⟩ := d'
      cases segment_unique a a' rfl
      cases (b.deterministic b').1
      cases segment_unique l l' rfl
      cases StreamMsOut.RISCV64.unique r r'
      exact segment_unique j j' rfl
    · rename_i side
      rw [if_neg side] at d'
      obtain ⟨_,a,b⟩ := d
      obtain ⟨_,a',b'⟩ := d'
      cases segment_unique a a' rfl
      exact StreamMsProto.RISCV64.unique b b'
  cases eq
  exact segment_unique f f' rfl

theorem goodFirst (c : Call) : Good c (firstTrace c) := by
  intro o ho a n data
  simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.writable]

theorem goodSelect (c : Call) : Good c (selectTrace c) := by
  intro o ho a n data
  simp only [selectTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.writable]

theorem goodMiddle (c : Call) : Good c (middleTrace c) := by
  intro o ho a n data
  simp only [middleTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.writable]

theorem goodApp (c : Call) : Good c (appTrace c) := by
  intro o ho a n data
  simp only [appTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.writable]

theorem goodEnd (c : Call) : Good c (endTrace c) := by
  intro o ho a n data
  simp only [endTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.writable]

theorem goodJump (c : Call) : Good c (jumpTrace c) := by
  intro o ho a n data
  simp only [jumpTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;> simp [event] at data
  all_goals rw [← data.1,← data.2]; simp [Call.readable,Call.writable]

theorem safe (e : Boundary c p s) : Safe c := by
  refine ⟨goodFirst c,goodEnd c,?_⟩
  split
  · rename_i side
    obtain ⟨hs,_,g⟩ := gossipEntry e side
    exact ⟨goodSelect c,hs,goodMiddle c,StreamMsOut.RISCV64.safe g,goodJump c⟩
  · rename_i side
    obtain ⟨_,g⟩ := appEntry e side
    exact ⟨goodApp c,StreamMsProto.RISCV64.safe g⟩

theorem tracePublic : PublicTraceClaim := by
  intro c p s t bytes es d et len
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  unfold events
  by_cases side : c.q.proposals = 0
  · have side' : d.q.proposals = 0 := side
    rw [if_pos side,if_pos side']
    rfl
  · have side' : d.q.proposals ≠ 0 := side
    obtain ⟨x,hx⟩ := appEntry es side
    obtain ⟨y,hy⟩ := appEntry et side'
    obtain ⟨_,_,_,_,eq⟩ := StreamMsProto.RISCV64.tracePublic c.app p x y bytes hx hy len
    change StreamMsProto.RISCV64.events c.app = StreamMsProto.RISCV64.events d.app at eq
    rw [if_neg side,if_neg side',eq]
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
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,GsProposal.RISCV64.equal.timing,
    StreamMsOut.RISCV64.equal.timing,StreamMsProto.RISCV64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,⟨st,pc,val,sp,lr,eq⟩,_⟩ := verified e
  · exact ⟨t,run,val,correct e.valid,eq⟩
  · exact ⟨t,run,st,pc,sp,lr⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.StreamPropose.RISCV64
