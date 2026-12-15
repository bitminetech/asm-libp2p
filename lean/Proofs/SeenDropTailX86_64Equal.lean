import Requirements.SeenDropTailX86_64Equal
import Proofs.SeenDropTailX86_64Enter
namespace Libp2p.SeenDropTail.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem bound (e : Boundary r b s q) : (events b s q).length ≤ 5 + 1000 * q.del.slots := by
  by_cases h : q.used = 0
  · simp [events,prologue,h] <;> omega
  have bd := IdxDel.X86_64.traceBound (b+15) s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp (e.inner h).valid
  simp only [events,prologue,if_neg h,List.length_append,List.length_cons,List.length_nil]
  change (IdxDel.X86_64.events (b+15) s q.del).length ≤ _ at bd
  omega

theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u :=
by
  unfold Run at h g
  split at h
  · rename_i emp
    rw [if_pos emp] at g
    exact segment_unique h g rfl
  · rename_i nz
    rw [if_neg nz] at g
    obtain ⟨a,first,last⟩ := h
    obtain ⟨b,first',last'⟩ := g
    cases segment_unique first first' rfl
    exact IdxDel.X86_64.segment_unique last last' rfl

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧
      t.mem = result s q ∧ Footprint s t q := by
  by_cases emp : q.used = 0
  · obtain ⟨t,seg,abi,status,mem⟩ := empty e emp
    refine ⟨t,by rw [Run,if_pos emp]; exact seg,abi,status,by rw [mem,result,reference,if_pos emp],?_⟩
    unfold Footprint
    rw [mem]
    simp
  obtain ⟨u,seg,h⟩ := decrement e emp
  have st := stable h
  obtain ⟨t,run,abi,status,mem,foot⟩ := IdxDel.X86_64.verified (enter e emp h)
  refine ⟨t,?_,?_,status,?_,?_⟩

  · rw [Run,if_neg emp]
    refine ⟨u,seg,?_⟩
    obtain ⟨_,_,_,sp,idx,key,tab,_⟩ := h
    unfold IdxDel.X86_64.Run IdxDel.X86_64.events at run
    rwa [idx,key,tab,sp] at run
  · obtain ⟨_,_,kept,sp,_⟩ := id h
    refine ⟨?_,abi.2.1.trans (returnWord e h),by rw [abi.2.2.1,sp],abi.2.2.2⟩
    obtain ⟨a,b,c,d,f,g,i,j,l,m,n⟩ := kept
    obtain ⟨aa,bb,cc,dd,ff,gg,ii,jj,ll,mm,nn⟩ := abi.1
    exact ⟨aa.trans a,bb.trans b,cc.trans c,dd.trans d,ff.trans f,gg.trans g,ii.trans i,
      jj.trans j,ll.trans l,mm.trans m,nn.trans n⟩
  · obtain ⟨_,_,_,_,idx,_,_,m⟩ := h
    rw [mem,IdxDel.X86_64.result,idx,m,result,reference,if_neg emp]
    rfl
  · obtain ⟨_,_,_,_,idx,_⟩ := h
    intro a ha
    apply Eq.trans _ (st a (fun hc => ha (.inl hc)))
    apply foot
    unfold IdxDel.X86_64.owned
    rw [idx]
    exact fun hc => ha (.inr hc)

theorem tracePublic : PublicTraceClaim := by
  intro r b s t q es et a d h stack cnt
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,prologue,IdxDel.X86_64.events,cnt,a,d,h,stack]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,IdxDel.X86_64.equal.timing.1,tracePublic⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · refine ⟨t,run,status,mods,?_⟩
    intro absent
    rw [mods,result,reference,if_pos absent]
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.SeenDropTail.X86_64
