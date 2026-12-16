import Requirements.GSSendExtX86_64Equal
import Proofs.GSSendExtX86_64Send
namespace Libp2p.GSSendExt.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




section
open GSRpc.X86_64
theorem GSRpcTrace (b : Word) (q : GSRpc.Request) (same : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi) (stack : s.regs.rsp = t.regs.rsp) :
    GSRpc.X86_64.events b s q = GSRpc.X86_64.events b t q := by
  have mid : GSRpc.X86_64.middle b s q = GSRpc.X86_64.middle b t q := by
    exact matchesCall (t:=GSRpc.X86_64.nested s) same input (show GSRpc.X86_64.frame s = GSRpc.X86_64.frame t by rw [GSRpc.X86_64.frame,GSRpc.X86_64.frame,stack]) b q

  simp only [GSRpc.X86_64.events,GSRpc.X86_64.before,GSRpc.X86_64.initial,saveBody,GSRpc.X86_64.reserve,mid,GSRpc.X86_64.afterCall,
    checkChunk,writePhase,prepareWrite,writeKey,keyAt,origin,GSRpc.X86_64.exitPhase,GSRpc.X86_64.frame,same,input,stack,GSRpc.X86_64.slot]

end

section
open GSPush.X86_64
theorem GSPushTrace (b : Word) (q : GSPush.Request) (same : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi) (stack : s.regs.rsp = t.regs.rsp) :
    GSPush.X86_64.events b s q = GSPush.X86_64.events b t q := by
  simp only [GSPush.X86_64.events,GSPush.X86_64.before,gates,appendTrace,tagPhase,flagsPhase,peerPhase,sizePhase,chunkPhase,
    attachPhase,releasePhase,GSPush.X86_64.middle,GSPush.X86_64.afterCall,GSPush.X86_64.frame,GSPush.X86_64.slot,same,input,stack]

end

theorem traceEq (b : Word) (q : Request) (same : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi) (stack : s.regs.rsp = t.regs.rsp) :
    events b s q = events b t q := by
  have rpcEq : rpcEvents b s q = rpcEvents b t q := by
    exact GSRpcTrace (s:=nested s) (t:=nested t) _ _ same input
      (show frame s = frame t by rw [frame,frame,stack])
  have pushEq : pushEvents b s q = pushEvents b t q := by
    exact GSPushTrace (s:=nested s) (t:=nested t) _ _ same input
      (show frame s = frame t by rw [frame,frame,stack])
  simp only [events,initial,reservePhase,checkPhase,fillPhase,exitPhase,rpcEq,pushEq,
    frame,same,input,stack,slot]

theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨x,y,l,m,n⟩ := h
  obtain ⟨x',y',l',m',n'⟩ := g
  cases segment_unique l l' rfl
  suffices y = y' by cases this; exact segment_unique n n' rfl
  unfold Body at m m'
  by_cases flag : q.enabled = 0 <;> simp only [flag,↓reduceIte] at m m'
  · exact m.trans m'.symm
  obtain ⟨v,w,z,first,_,_,_,call,nextStep,rest⟩ := m
  obtain ⟨v',w',z',first',_,_,_,call',nextStep',rest'⟩ := m'
  cases segment_unique first first' rfl
  cases GSRpc.X86_64.unique call call'
  cases segment_unique nextStep nextStep' rfl
  unfold Dispatch at rest rest'
  by_cases skip : place q = 0 <;> simp only [skip,↓reduceIte] at rest rest'
  · exact rest.trans rest'.symm
  obtain ⟨i,a,_,_,_,c⟩ := rest
  obtain ⟨i',a',_,_,_,c'⟩ := rest'
  cases segment_unique a a' rfl
  exact GSPush.X86_64.unique c c'

theorem bound (run : Run r b s t q) : (events b s q).length ≤ 4020 := by
  obtain ⟨_,_,_,m,_⟩ := run
  unfold events
  unfold Body at m
  by_cases flag : q.enabled = 0 <;> simp only [flag,↓reduceIte] at m ⊢
  · simp [initial,exitPhase]
  obtain ⟨_,_,_,_,_,entry,eq,_,_,rest⟩ := m
  have first := GSRpc.X86_64.bound entry
  rw [eq] at first
  unfold Dispatch at rest
  by_cases skip : place q = 0 <;> simp only [skip,↓reduceIte] at rest ⊢
  · simp only [initial,reservePhase,checkPhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_,_,_,_,same,call⟩ := rest
  have last := GSPush.X86_64.bound call
  rw [same] at last
  simp only [initial,reservePhase,checkPhase,fillPhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.GSSendExt.X86_64
