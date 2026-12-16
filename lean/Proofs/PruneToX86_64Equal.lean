import Requirements.PruneToX86_64Equal
import Proofs.PruneToX86_64Begin
import Proofs.PruneToX86_64Called
import Proofs.PruneToX86_64Restore
import Proofs.PruneToReference
namespace Libp2p.PruneTo.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨u1,v1,x,y,l,round1,_,j,run,_,last⟩ := h
  obtain ⟨u2,v2,x',y',l',round2,_,j',run',_,last'⟩ := g
  cases segment_unique l l' rfl
  cases BackoffSecs.X86_64.PruneCall.unique round1 round2
  cases segment_unique j j' rfl
  cases GSSendPrune.X86_64.unique run run'
  exact segment_unique last last' rfl

theorem bound (v : Valid q) (run : Run r b s t q) : (events b s q).length ≤ 7046 := by
  obtain ⟨_,_,_,_,_,_,_,_,mid,eq,_⟩ := run
  have h := GSSendPrune.X86_64.bound v.prune mid
  rw [eq] at h
  have conv : (conversion b s).length = 14 := by simp [conversion,BackoffSecs.X86_64.path]
  simp only [events,List.length_append,initial,epilogue,middle,List.length_map,conv,List.length_cons,List.length_nil]
  omega

theorem traceEq (b : Word) (q : Request) (p : s.regs.rdi = t.regs.rdi)
    (a : s.regs.rsi = t.regs.rsi) (sp : s.regs.rsp = t.regs.rsp) :
    events b s q = events b t q := by
  have mid := GSSendPrune.X86_64.traceEq (s:=nested s) (t:=nested t) (b-7584) q.prune p
    (show frame s+32 = frame t+32 by rw [frame,frame,sp])
    (show frame s = frame t by rw [frame,frame,sp])
  simp only [events,mid,initial,epilogue,middle,conversion,frame,p,a,sp]

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨v,first,h,p,a⟩ := beginHeader e
  obtain ⟨w,round,ce,post⟩ := roundCall e h p a
  obtain ⟨x,next,h,p,a⟩ := prepareSend e post
  obtain ⟨y,mid,eq,c,zero,d⟩ := invoke e h p a
  obtain ⟨t,last,abi,status,mem⟩ := restore e c zero d
  refine ⟨t,⟨v,w,x,y,first,round,ce,next,mid,eq,last⟩,abi,status,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact d

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,traceEq b q same input stack⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    refine ⟨?_,BackoffSecs.X86_64.equal,GSSendPrune.X86_64.equal⟩
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,BackoffSecs.X86_64.equal.timing,GSSendPrune.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e.valid run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩


end Libp2p.PruneTo.X86_64
