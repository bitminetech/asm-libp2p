import Models.ShellFlushX86_64LinuxNative
namespace Libp2p.ShellFlush.X86_64.Linux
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

def resumeRun (_r : Rights) (b : Word) (s : Cpu) (rc : Reply) (post : Continue) (v : Cpu) :=
  post v (answered b s rc)

def Sends (r : Rights) (b : Word) (s : Cpu) (l : ShellDrop.Lease)
    (post : Continue) : List Attempt → Cpu → List Observation → Prop
  | [], y, tr => post y tr
  | x::xs, y, tr =>
    ∃ u, Single r b y (tr ++ sendTrace b s) u ∧ SendReady r b s l x u ∧
      ∀ v, SendReply x.reply u v →
        resumeRun r b s x.reply (Sends r b s l post xs) v

end Libp2p.ShellFlush.X86_64.Linux
