import Models.YamuxEmitX86_64Space
import Proofs.YamuxEmitX86_64Invoke
import Proofs.YamuxEmitX86_64Transfer
namespace Libp2p.YamuxEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

theorem childWrites {r : Rights} {v : Invocation} {s t : Cpu} {P : Word → Prop}
    (h : Child r v s t) (space : Space P v s) :
    Agree P s.mem t.mem := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  obtain ⟨args,entry,run⟩ := h
  cases job with
  | header val =>
    obtain ⟨y,yRun,out,_⟩ := YamuxHeader.X86_64.equal.memorySafety _ _ _ entry
    have h : Child r ⟨b,back,stack,buf,q,.header val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun j hj eq => hx (eq.symm ▸ space j hj))
  | consume res val =>
    obtain ⟨y,yRun,out,_⟩ := ChunkTake.X86_64.equal.memorySafety _ _ _ _ entry
    have h : Child r ⟨b,back,stack,buf,q,.consume res val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x a))

end Libp2p.YamuxEmit.X86_64
