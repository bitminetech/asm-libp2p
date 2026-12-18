import Models.ShellFlushX86_64LinuxTrace
namespace Libp2p.ShellFlush.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def response : Reply → Word
  | .accepted n => word n
  | .blocked => -11
  | .failed e => -(word e)

def errorCode : Reply → Nat
  | .accepted _ => 0
  | .blocked => 11
  | .failed e => e

def rawResult (rc : Reply) : Word :=
  response rc


structure Native (r : Rights) (b dest back : Word) (u : Cpu) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  stack : u.regs.rsp.toNat % 16 = 0
  executable : r.execute u.rip 2
  resume : u.rip+2 = back
  trap : ImageLoaded b u.mem ∧ image[96]? = some 0x0f ∧ image[97]? = some 0x05

structure SendReady (r : Rights) (b : Word) (s : Cpu) (l : ShellDrop.Lease)
    (x : Attempt) (u : Cpu) : Prop where
  native : Native r b (api b) (resume b) u
  sole : ShellDrop.Eligible l
  socket : u.regs.rdi = l.socket
  address : u.regs.rsi = payload s + word x.offset
  size : u.regs.rdx = word x.length
  flags : u.regs.r10 = 16448
  readable : r.read (payload s + word x.offset) x.length
  bytes : ∀ j < x.length, u.mem.read (payload s + word x.offset + word j) =
    s.mem.read (payload s + word x.offset + word j)
  destination : u.regs.r8 = 0 ∧ u.regs.r9 = 0
  number : u.regs.rax = 44

structure Resume (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = u.rip+2
  stack : v.regs.rsp = u.regs.rsp
  keep : Kept u v
  memory : v.mem = u.mem


def SendReply (rc : Reply) (u v : Cpu) :=
  Resume u v ∧ v.regs.rax = rawResult rc

def AtCall (s : Cpu) (p back n d err : Word) (u : Cpu) :=
  u.rip = p ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = frame s ∧
    u.rip+2 = back ∧ u.regs.rbx = context s ∧
    u.regs.rbp = events s ∧ u.regs.r12 = n ∧
    u.regs.r13 = d ∧ u.regs.r14 = err

end Libp2p.ShellFlush.X86_64.Linux
