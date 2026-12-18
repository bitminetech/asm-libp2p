import Models.ShellFlushX86_64WindowsNative
namespace Libp2p.ShellFlush.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


abbrev Continue := Cpu → List Observation → Prop

def answered (b : Word) (s : Cpu) (rc : Reply) :=
  replyTrace b s ++ match rc with
    | .blocked => []
    | .accepted 0 => zeroTrace b s
    | .failed _ => zeroTrace b s ++ testTrace b s ++ failedTrace b s
    | .accepted (_+1) => zeroTrace b s ++ testTrace b s ++ creditTrace b s

def resumeRun (r : Rights) (b : Word) (s : Cpu) (rc : Reply) (post : Continue) (v : Cpu) :=
  if rawResult rc = -1 then
    ∃ u, Single r b v (checkTrace b s ++ errnoTrace b s) u ∧
      Native r b (errnoBase b) (b+101) u ∧
      ∀ t, ErrorReply (errorCode rc) u t → post t (negativeTrace b s ++ answered b s rc)
  else post v (checkTrace b s ++ answered b s rc)

def Sends (r : Rights) (b : Word) (s : Cpu) (l : ShellDrop.Lease)
    (post : Continue) : List Attempt → Cpu → List Observation → Prop
  | [], y, tr => post y tr
  | x::xs, y, tr =>
    ∃ u, Single r b y (tr ++ sendTrace b s) u ∧ SendReady r b s l x u ∧
      ∀ v, SendReply x.reply u v →
        resumeRun r b s x.reply (Sends r b s l post xs) v

end Libp2p.ShellFlush.X86_64.Windows
