import Models.MplexEmitX86_64Space
import Proofs.MplexEmitX86_64Invoke
import Proofs.MplexEmitX86_64Transfer
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

attribute [local instance] placement

theorem childWrites {r : Rights} {v : Invocation} {s t : Cpu} {P : Word → Prop}
    (h : Child r v s t) (mem : ResultMemory v s t) (space : Space P v s) :
    Agree P s.mem t.mem := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  obtain ⟨args,input,entry,run⟩ := h
  cases job with
  | header val =>
    intro x hx
    exact mem.frame x (fun w => hx (space x w))
  | consume res val =>
    obtain ⟨y,yRun,out,_⟩ := ChunkTake.X86_64.equal.memorySafety _ _ _ _ entry
    have h : Child r ⟨b,back,stack,buf,q,.consume res val⟩ s t := ⟨args,input,entry,run⟩
    have ey := childUnique h ⟨args,input,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x a))

end Libp2p.MplexEmit.X86_64
