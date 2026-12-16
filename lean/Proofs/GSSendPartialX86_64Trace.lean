import Proofs.GSSendPartialSlices
import Requirements.GSSendPartialX86_64Equal
import Proofs.GSSendPartialX86_64Fill
namespace Libp2p.GSSendPartial.X86_64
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

  simp only [GSRpc.X86_64.events,GSRpc.X86_64.before,GSRpc.X86_64.initial,GSRpc.X86_64.saveBody,GSRpc.X86_64.reserve,mid,GSRpc.X86_64.afterCall,
    checkChunk,writePhase,GSRpc.X86_64.prepareWrite,GSRpc.X86_64.writeKey,GSRpc.X86_64.keyAt,GSRpc.X86_64.origin,GSRpc.X86_64.exitPhase,GSRpc.X86_64.frame,same,input,stack,GSRpc.X86_64.slot]

end

section
open GSPush.X86_64
theorem GSPushTrace (b : Word) (q : GSPush.Request) (same : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi) (stack : s.regs.rsp = t.regs.rsp) :
    GSPush.X86_64.events b s q = GSPush.X86_64.events b t q := by
  simp only [GSPush.X86_64.events,GSPush.X86_64.before,gates,appendTrace,tagPhase,flagsPhase,peerPhase,sizePhase,chunkPhase,
    attachPhase,releasePhase,GSPush.X86_64.middle,GSPush.X86_64.afterCall,GSPush.X86_64.frame,GSPush.X86_64.slot,same,input,stack]

end

theorem traceEq (b : Word) (q : Request) (same : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi) (stack : s.regs.rsp = t.regs.rsp) (ev : eventPtr s = eventPtr t) :
    events b s q = events b t q := by
  have rpcEq : rpcEvents b s q = rpcEvents b t q := by
    exact GSRpcTrace (s:=nested s) (t:=nested t) _ _ same input
      (show frame s = frame t by rw [frame,frame,stack])
  have pushEq : pushEvents b s q = pushEvents b t q := by
    exact GSPushTrace (s:=nested s) (t:=nested t) _ _ same input
      (show frame s = frame t by rw [frame,frame,stack])
  simp only [events,before,initial,ev,reservePhase,checkPhase,fillPhase,prepareWrite,queuePhase,origin,exitPhase,rpcEq,pushEq,
    frame,same,input,stack,slot]

theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨y,m,n⟩ := h
  obtain ⟨y',m',n'⟩ := g
  suffices y = y' by cases this; exact segment_unique n n' rfl
  unfold Body at m m'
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

open GSRpc (stepsBound writesBound code codeLimit)

theorem copyBound (b a p : Word) (n : Nat) : (copies b a p n).length ≤ 8*n+2 := by
  induction n generalizing a p with
  | zero => simp [copies,copyDone]
  | succ n ih =>
    rw [copies,List.length_append]
    have := ih (a+1) (p+1)
    simp only [copyByte,List.length_cons,List.length_nil]
    omega

theorem measureBound (b : Word) (d : Word) (fs : List Part) :
    (measure b d fs).length ≤ 50*fs.length + 3 := by
  induction fs generalizing d with
  | nil => simp [measure,sizeKey]
  | cons f fs ih =>
    have tick := stepsBound (outerRound b) (by simp [outerRound]) (code f.size).length
    have next := ih (d+24)
    have len := codeLimit f.size
    rw [measure]
    simp only [sizeKey,lengthStart,sizeNext,List.length_cons,List.length_append,List.length_nil]
    omega

theorem partsBound (b : Word) (src d x : Word) (fs : List Part) :
    (emitParts b src d x fs).length ≤ 110*fs.length + 3 + 8*(pack fs).length := by
  induction fs generalizing d x with
  | nil => simp [emitParts,readKey,pack]
  | cons f fs ih =>
    have tick := writesBound (outerMore b) (outerLast b) (by intro; simp [outerMore])
      (by intro; simp [outerLast]) (x+1) (code f.size).length
    have len := codeLimit f.size
    have cp := copyBound b (src+f.offset) (x+1+word (code f.size).length) f.bytes.length
    have next := ih (d+24) (x+word f.encode.length)
    have bytes : f.bytes.length ≤ f.encode.length := by
      rw [encodeEq,wirePart,List.length_cons,List.length_append]
      omega
    rw [emitParts,pack_cons]
    simp only [readKey,writeKey,prepareCopy,writeNext,List.length_cons,List.length_append,List.length_nil]
    omega

theorem bound (v : Valid q) (run : Run r b s t q) : (events b s q).length ≤ 9000 + 8*(GSSendPartial.payload q).length := by
  have cnt := partCount v
  have ms := measureBound b s.regs.rsi q.parts
  have ps := partsBound b (eventPtr s) s.regs.rsi (origin s q) q.parts
  change _ ≤ 9000 + 8*(pack q.parts).length
  obtain ⟨_,m,_⟩ := run
  unfold events
  unfold Body at m
  obtain ⟨_,_,_,_,_,entry,eq,_,_,rest⟩ := m
  have first := GSRpc.X86_64.bound entry
  rw [eq] at first
  unfold Dispatch at rest
  by_cases skip : place q = 0 <;> simp only [skip,↓reduceIte] at rest ⊢
  · simp only [before,initial,reservePhase,checkPhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_,_,_,_,same,call⟩ := rest
  have last := GSPush.X86_64.bound call
  rw [same] at last
  simp only [before,initial,reservePhase,checkPhase,fillPhase,prepareWrite,queuePhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.GSSendPartial.X86_64
