import Models.OnStreamResetX86_64Contract

namespace Libp2p.OnStreamReset.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def before (b : Word) (s : Cpu) (q : Request) : List Observation :=
  let p := OnStreamClose.record s.regs.rdi q.row
  OnStreamClose.route q.row
    [⟨b,4,none,none⟩, ⟨b+4,4,some (s.regs.rsi+16,8),none⟩, ⟨b+8,3,none,none⟩, ⟨b+11,7,some (s.regs.rdi+1320,8),none⟩, ⟨b+18,2,none,none⟩]
    [⟨b+20,7,none,none⟩, ⟨b+27,7,some (s.regs.rdi+1312,8),none⟩, ⟨b+34,4,some (p,8),none⟩, ⟨b+38,4,none,none⟩, ⟨b+42,3,none,none⟩, ⟨b+45,2,none,none⟩]
    [⟨b+47,4,none,none⟩, ⟨b+51,2,none,none⟩]
    [⟨b+53,6,some (p+32,8),none⟩, ⟨b+59,2,none,none⟩]
    [⟨b+61,5,some (p+24,8),none⟩, ⟨b+66,7,none,none⟩, ⟨b+73,2,none,none⟩]
    [⟨b+75,4,none,some (frame s,8)⟩, ⟨b+79,3,none,none⟩, ⟨b+82,5,none,some (link s,8)⟩]
    []

def resume (b : Word) (s : Cpu) : List Observation := [⟨b+87,2,none,none⟩, ⟨b+89,4,none,none⟩, ⟨b+93,1,some (s.regs.rsp,8),none⟩]

def events (b : Word) (s : Cpu) (q : Request) :=
  before b s q ++ (if found q then StreamReset.X86_64.events (b+400) (seed b s q) q.reset else []) ++ resume b s

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) :=
  ∃ u, Segment r b s (before b s q) u ∧
    (if found q then ∃ v, StreamReset.X86_64.Boundary r (b+400) u q.reset ∧
      StreamReset.X86_64.Run r (b+400) u v q.reset ∧
      StreamReset.X86_64.events (b+400) u q.reset = StreamReset.X86_64.events (b+400) (seed b s q) q.reset ∧
      Segment r b v (resume b s) t
    else Segment r b u (resume b s) t)

end Libp2p.OnStreamReset.X86_64
