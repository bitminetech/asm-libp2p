import Models.ShellFlushX86_64MacOSNative
namespace Libp2p.ShellFlush.X86_64.MacOS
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

def resumeRun (r : Rights) (τ : Word) (b : Word) (s : Cpu) (rc : Reply) (post : Continue) (v : Cpu) :=
  if rawResult rc = -1 then
    ∃ u, Single r b v (checkTrace b s ++ errnoTrace b s) u ∧
      Native r b (errnoBase b) (b+100) u ∧
      ∀ t, ErrorReply τ (errorCode rc) u t → post t (negativeTrace b τ ++ answered b s rc)
  else post v (checkTrace b s ++ answered b s rc)

def Sends (r : Rights) (τ : Word) (b : Word) (s : Cpu) (l : ShellDrop.Lease)
    (post : Continue) : List Attempt → Cpu → List Observation → Prop
  | [], y, tr => post y tr
  | x::xs, y, tr =>
    ∃ u, Single r b y (tr ++ sendTrace b s) u ∧ SendReady r b s l x u ∧
      ∀ v, SendReply τ x.reply u v →
        resumeRun r τ b s x.reply (Sends r τ b s l post xs) v

end Libp2p.ShellFlush.X86_64.MacOS
