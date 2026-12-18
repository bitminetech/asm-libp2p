import Models.QuicEmitX86_64Space
import Proofs.QuicEmitX86_64Invoke
import Proofs.QuicEmitX86_64Transfer
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

theorem childWrites {r : Rights} {v : Invocation} {s t : Cpu} {P : Word → Prop}
    (h : Child r v s t) (space : Space P v s) :
    Agree P s.mem t.mem := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  obtain ⟨args,entry,run⟩ := h
  cases job with
  | reset val =>
    obtain ⟨y,yRun,_,out⟩ := QReset.X86_64.equal.memorySafety _ _ _ entry
    have h : Child r ⟨b,back,stack,buf,q,.reset val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x (.inl a))) (fun a => hx (space x (.inr a)))
  | reserve val =>
    obtain ⟨y,yRun,_,_,out⟩ := QEvent.X86_64.equal.memorySafety _ _ _ entry
    have h : Child r ⟨b,back,stack,buf,q,.reserve val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x a))
  | handle =>
    obtain ⟨y,yRun,out,_⟩ := StreamHandle.X86_64.equal.memorySafety _ _ _ _ entry
    have h : Child r ⟨b,back,stack,buf,q,.handle⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x (.inl a))) (fun a => hx (space x (.inr a)))
  | room hd =>
    obtain ⟨y,yRun,out,_⟩ := ShellRoom.X86_64.equal.memorySafety _ _ entry.1
    have h : Child r ⟨b,back,stack,buf,q,.room hd⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x a))
  | consume res val =>
    obtain ⟨y,yRun,out,_⟩ := ChunkTake.X86_64.equal.memorySafety _ _ _ _ entry
    have h : Child r ⟨b,back,stack,buf,q,.consume res val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x a))

end Libp2p.QuicEmit.X86_64
