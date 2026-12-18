import Models.ShellFlushX86_64MacOSDispatch
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


abbrev Final := Cpu → Prop

def finishRun (r : Rights) (b : Word) (s : Cpu) (out : Final) (y : Cpu) (tr : List Observation) :=
  ∃ t, Single r b y (tr ++ okTrace b s ++ leaveTrace b s) t ∧ out t

def launch (r : Rights) (τ : Word) (b : Word) (s : Cpu) (q : ShellConnEvent.Request) (l : ShellDrop.Lease)
    (send : Service) (out : Final) (post : Continue) :=
  let enter := saveTrace b s ++ emptyTrace b s
  let reserve := enter ++ roomTrace b s
  if used s = 0 then finishRun r b s out s enter
  else if q.room < 64 then ∃ t, Single r b s (reserve ++ leaveTrace b s) t ∧ out t
  else Sends r τ b s l post (plan q (used s) send) s (reserve ++ readyTrace b s)

end Libp2p.ShellFlush.X86_64.MacOS
