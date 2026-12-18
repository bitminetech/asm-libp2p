import Models.ShellAcceptPendingX86_64LinuxAccess
namespace Libp2p.ShellAcceptPending.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def dest (s : Cpu) (q : Request) := events s+word q.cursor

def Temporary (s : Cpu) (q : Request) (x : Word) :=
  (stack s x ∧ ¬∃ j : Nat, 248 ≤ j ∧ j+8 ≤ 296 ∧ Region (frame s+word j) 8 x) ∨ extra s q x

def Unpublished (s : Cpu) (q : Request) (m : Mem) :=
  ∀ x, ¬stack s x → ¬extra s q x → m.read x = s.mem.read x

def ReadyArgs (s : Cpu) (q : Request) (u : Cpu) :=
  u.regs.rdi = q.listener ∧
  u.regs.rsi = desc s ∧ u.regs.rdx = desc s + 128

abbrev Next := Reply → Cpu → Prop

def ServiceMap (r : Rights) (_b : Word) (s : Cpu) (_q : Request) :=
  ∀ j n, j+n ≤ 136 → r.write (desc s+word j) n

structure AcceptReply (s u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = u.rip+2
  stack : v.regs.rsp = u.regs.rsp
  keep : Kept u v
  limit : (v.regs.rax).toNat < 2^63 → (sourceValue s v.mem).extent.toNat ≤ 128
  changes : ∀ x, ¬Region (desc s) 132 x → v.mem.read x = u.mem.read x

def Opened (r : Rights) (b : Word) (s : Cpu) (q : Request) (u : Cpu) (next : Next) :=
  ReadyArgs s q u ∧ AcceptNative r b (acceptPC b) (acceptRet b) u ∧
    u.regs.r10 = 526336 ∧ u.regs.rax = 288 ∧
    u.mem.readSize .q (desc s+128) = 128 ∧
    (∀ j n, j+n ≤ 136 → r.write (desc s+word j) n) ∧
    ∀ v, AcceptReply s u v → next ⟨v.regs.rax,sourceValue s v.mem⟩ v

end Libp2p.ShellAcceptPending.X86_64.Linux
