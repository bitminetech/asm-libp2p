import Models.ShellFlushX86_64MacOSTrace
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def response : Reply → Word
  | .accepted n => word n
  | .blocked => -35
  | .failed e => -(word e)

def errorCode : Reply → Nat
  | .accepted _ => 0
  | .blocked => 35
  | .failed e => e

def rawResult (rc : Reply) : Word :=
  match rc with | .accepted n => word n | _ => -1


structure Native (r : Rights) (_b dest back : Word) (u : Cpu) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 5
  resume : ret u = back
  returnRead : r.read u.regs.rsp 8
  extent : u.regs.rsp.toNat + 8 ≤ 2^64


structure SendReady (r : Rights) (b : Word) (s : Cpu) (l : ShellDrop.Lease)
    (x : Attempt) (u : Cpu) : Prop where
  native : Native r b (api b) (resume b) u
  sole : ShellDrop.Eligible l
  socket : u.regs.rdi = l.socket
  address : u.regs.rsi = payload s + word x.offset
  size : u.regs.rdx = word x.length
  flags : u.regs.rcx = 128
  readable : r.read (payload s + word x.offset) x.length
  bytes : ∀ j < x.length, u.mem.read (payload s + word x.offset + word j) =
    s.mem.read (payload s + word x.offset + word j)

structure Resume (τ : Word) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  changes : ∀ x, ¬Region τ 4 x → v.mem.read x = u.mem.read x


def SendReply (τ : Word) (rc : Reply) (u v : Cpu) :=
  Resume τ u v ∧ v.regs.rax = rawResult rc

def ErrorReply (τ : Word) (err : Nat) (u v : Cpu) :=
  Resume τ u v ∧ v.regs.rax = τ ∧ v.mem.readSize .d τ = word err

def AtCall (s : Cpu) (p back n d err : Word) (u : Cpu) :=
  u.rip = p ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
    ret u = back ∧ u.regs.rbx = context s ∧
    u.regs.rbp = events s ∧ u.regs.r12 = n ∧
    u.regs.r13 = d ∧ u.regs.r14 = err

end Libp2p.ShellFlush.X86_64.MacOS
