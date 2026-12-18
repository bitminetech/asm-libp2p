import Models.ShellListenX86_64LinuxAccess
namespace Libp2p.ShellListen.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Temporary (s : Cpu) (q : Request) (x : Word) :=
  (stack s x ∧ ¬∃ j : Nat, 248 ≤ j ∧ j+8 ≤ 296 ∧ Region (frame s+word j) 8 x) ∨ extra s q x

def ReadyArgs (s : Cpu) (u : Cpu) :=
  u.regs.rdi = frame s + 48

abbrev Next := Word → Cpu → Prop

def ServiceMap (_r : Rights) (_b : Word) (s : Cpu) (_q : Request) :=
  s.regs.rsp.toNat % 16 = 8

end Libp2p.ShellListen.X86_64.Linux
