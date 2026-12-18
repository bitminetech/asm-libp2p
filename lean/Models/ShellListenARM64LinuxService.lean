import Models.ShellListenARM64LinuxAccess
namespace Libp2p.ShellListen.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Temporary (s : State) (q : Request) (x : Word) :=
  (stack s x ∧ ¬∃ j : Nat, 0 ≤ j ∧ j+8 ≤ 64 ∧ Contains (frame s+word j) 8 x) ∨ extra s q x

def ReadyArgs (s : State) (u : State) :=
  u.readReg64 .x0 = frame s + 96

abbrev Next := Word → State → Prop

def ServiceMap (_b : Word) (s : State) (_q : Request) :=
  s.sp.toNat % 16 = 0

end Libp2p.ShellListen.ARM64.Linux
