import Requirements.GSRpcX86_64Equal
import Proofs.GSRpcLimits
import Proofs.GSRpcX86_64Restore
namespace Libp2p.GSRpc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem segment_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)


theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨x,y,l,_,_,_,_,_,c,n⟩ := h
  obtain ⟨x',y',l',_,_,_,_,_,c',n'⟩ := g
  cases segment_unique l l' rfl
  cases GSAlloc.X86_64.segment_unique c c' rfl
  exact segment_unique n n' rfl

theorem bound (e : Boundary r b s q) : (events b s q).length ≤ 3000 := by
  have callee : (middle b s q).length ≤ 2600 := GSAlloc.X86_64.bound e.valid.heap
  have a := stepsBound (innerRound b) (by simp [innerRound]) (code q.length).length
  have d := stepsBound (outerRound b) (by simp [outerRound]) (code (body q)).length
  have h := writesBound (outerMore b) (outerLast b) (by intro; simp [outerMore])
    (by intro; simp [outerLast]) (origin s q) (code (body q)).length
  have j := writesBound (innerMore b) (innerLast b) (by intro; simp [innerMore])
    (by intro; simp [innerLast]) (keyAt s q+1) (code q.length).length
  have len := codeLimit q.length
  have len' := codeLimit (body q)
  unfold events before afterCall
  split <;> simp only [writePhase,prepareWrite,writeKey,finishBytes,initial,saveBody,reserve,
    checkChunk,exitPhase,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem matchesCall {t : Cpu} (pt : t.regs.rdi = s.regs.rdi) (ar : t.regs.rsi = s.regs.rsi)
    (rsp : t.regs.rsp = frame s) (b : Word) (q : Request) :
    GSAlloc.X86_64.events (b-2368) t q.heap = middle b s q := by
  unfold middle GSAlloc.X86_64.events
  have same : GSAlloc.X86_64.record (b-2368) t q.heap =
      GSAlloc.X86_64.record (b-2368) (nested s) q.heap := by
    funext x
    cases x <;> simp [GSAlloc.X86_64.record,GSAlloc.X86_64.arg,GSAlloc.X86_64.out,GSAlloc.X86_64.ptr,pt,ar,rsp,nested,Cpu.setReg,Regs.set,Value.writeView,Regs.get]
  rw [same]


theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧
      Footprint s t q ∧ (∀ t, t.regs.rdi = s.regs.rdi → t.regs.rsi = s.regs.rsi → t.regs.rsp = frame s → GSAlloc.X86_64.Safe t q.heap (middle b s q)) := by
  obtain ⟨u,pre,h⟩ := beforeRun e
  obtain ⟨v,call,ret⟩ := invest e h
  obtain ⟨w,phase,ready⟩ := choose e ret
  obtain ⟨z,ep,kept,status,mods⟩ := finish e ready
  refine ⟨z,⟨u,v,pre,boundary e h,h.state,h.request,h.stack,target h,call,phase.append ep⟩,
    kept,status,mods,?_,?_⟩
  · unfold Footprint
    rw [mods]
    exact finalOk e
  intro t pt ar rsp
  rw [←matchesCall pt ar rsp b q]
  exact GSAlloc.X86_64.safe e.valid.heap

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have mid : middle b s q = middle b t q := by
    exact matchesCall (t:=nested s) same input (show frame s = frame t by rw [frame,frame,stack]) b q

  exact ⟨_,_,left,right,by simp only [events,before,initial,saveBody,reserve,mid,afterCall,
    checkChunk,writePhase,prepareWrite,writeKey,keyAt,origin,exitPhase,frame,same,input,stack,slot]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.GSRpc.X86_64
