import Proofs.GSSendPartialX86_64Init
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem reserveBoundary (e : Boundary r b s q) (a : Args s t (b+8896) (b+85) (submitted b s q))
    (st : Stable (footprint s q) s.mem t.mem)
    (fields : GSRpc.Inputs (peek (submitted b s q)) s.regs.rdi s.regs.rsi (rpc q))
    (v : GSRpc.Valid (rpc q)) :
    GSRpc.X86_64.Boundary r (b+8896) t (rpc q) := by
  have env := e.reserveLayout
  have retEq : GSRpc.X86_64.ret t = b+85 := a.link
  refine ⟨v,
    ?_,
    a.pc,
    a.live,
    env.code,
    ?_,
    env.leafCode,
    env.lower,
    env.canonicalLeaf,
    env.canonicalNext,
    env.leaf25,
    env.leaf62,
    env.leaf65,
    env.leaf99,
    env.leaf149,
    env.leaf173,
    env.leaf237,
    env.leaf260,
    env.upper,
    ?_,
    env.c24,
    env.c44,
    env.c191,
    env.c124,
    env.c94,
    env.c182,
    env.c152,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_⟩
  · unfold GSRpc.X86_64.ImageLoaded
    rw [←env.codeImage]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact st _ fun h => (e.separate _ h).2.1 ⟨i,List.mem_range.mp hi,rfl⟩
  · unfold GSAlloc.X86_64.ImageLoaded
    rw [←env.callee]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact st _ fun h => (e.separate _ h).2.2.1 ⟨i,List.mem_range.mp hi,rfl⟩
  · rw [a.memory,a.state,a.request]
    exact fields
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.request
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.headerWrite
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.grants
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.requestSpan
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.requestAlignment
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.stateSpan
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.stateAlignment
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.alignedStack
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.retSlot
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.space
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.stack
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.disjoint
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.unaliased
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.separate
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.readReturn
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.canonicalRet
  · simp only [GSRpc.X86_64.owned,GSRpc.X86_64.stateBytes,GSRpc.X86_64.localBytes,GSRpc.X86_64.frame,GSRpc.X86_64.requestBytes,GSRpc.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.externalReturn

theorem publishBoundary (e : Boundary r b s q) (a : Args s t (b-48192) (b+235) (offered b s q))
    (st : Stable (footprint s q) s.mem t.mem)
    (fields : GSPush.Inputs (peek (offered b s q)) s.regs.rdi s.regs.rsi q.push)
    (v : GSPush.Valid q.push) :
    GSPush.X86_64.Boundary r (b-48192) t q.push := by
  have env := e.publishLayout
  have retEq : GSPush.X86_64.ret t = b+235 := a.link
  refine ⟨v,
    ?_,
    a.pc,
    a.live,
    env.code,
    ?_,
    env.leafCode,
    env.lower,
    env.canonicalLeaf,
    env.canonicalNext,
    env.c77,
    env.c127,
    env.c130,
    env.c141,
    env.c161,
    env.c195,
    env.c198,
    env.upper,
    ?_,
    env.c139,
    env.c112,
    env.c116,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_⟩
  · unfold GSPush.X86_64.ImageLoaded
    rw [←env.codeImage]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact st _ fun h => (e.separate _ h).2.2.2.1 ⟨i,List.mem_range.mp hi,rfl⟩
  · unfold HeapFree.X86_64.ImageLoaded
    rw [←env.callee]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact st _ fun h => (e.separate _ h).2.2.2.2.1 ⟨i,List.mem_range.mp hi,rfl⟩
  · rw [a.memory,a.state,a.request]
    exact fields
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.peerRead
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.peerWrite
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.input
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.grants
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.requestSpan
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.requestAlignment
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.stateSpan
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.stateAlignment
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.alignedStack
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.retSlot
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.space
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.stack
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.disjoint
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.unaliased
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.separate
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.readReturn
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.canonicalRet
  · simp only [GSPush.X86_64.owned,GSPush.X86_64.stateBytes,GSPush.X86_64.localBytes,GSPush.X86_64.frame,GSPush.X86_64.slot,a.state,a.request,a.stack,retEq]
    exact env.externalReturn

end Libp2p.GSSendPartial.X86_64
