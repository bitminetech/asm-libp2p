import Models.ShellFlushX86_64WindowsTrace
namespace Libp2p.ShellFlush.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def response : Reply → Word
  | .accepted n => word n
  | .blocked => -10035
  | .failed e => -(word e)

def errorCode : Reply → Nat
  | .accepted _ => 0
  | .blocked => 10035
  | .failed e => e

def rawResult (rc : Reply) : Word :=
  match rc with | .accepted n => word n | _ => -1


def signed32 (y : Word) : Word :=
  let lo := y &&& 0xffffffff#64
  if y.getLsbD 31 then lo ||| 0xffffffff00000000#64 else lo

structure Native (r : Rights) (_b dest back : Word) (u : Cpu) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 6
  resume : ret u = back
  returnRead : r.read u.regs.rsp 8
  extent : u.regs.rsp.toNat + 40 ≤ 2^64
  home : r.write (u.regs.rsp+8) 32


structure SendReady (r : Rights) (b : Word) (s : Cpu) (l : ShellDrop.Lease)
    (x : Attempt) (u : Cpu) : Prop where
  native : Native r b (api b) (resume b) u
  sole : ShellDrop.Eligible l
  socket : u.regs.rcx = l.socket
  address : u.regs.rdx = payload s + word x.offset
  size : u.regs.r8 = word x.length
  flags : u.regs.r9 = 0
  readable : r.read (payload s + word x.offset) x.length
  bytes : ∀ j < x.length, u.mem.read (payload s + word x.offset + word j) =
    s.mem.read (payload s + word x.offset + word j)

structure Resume (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  home : ∀ p, ¬Region (u.regs.rsp+8) 32 p → v.mem.read p = u.mem.read p


def SendReply (rc : Reply) (u v : Cpu) :=
  Resume u v ∧ signed32 (v.regs.rax) = rawResult rc

def ErrorReply (err : Nat) (u v : Cpu) :=
  Resume u v ∧ (v.regs.rax &&& 4294967295#64) = word err

def AtCall (s : Cpu) (p back n d err : Word) (u : Cpu) :=
  u.rip = p ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
    ret u = back ∧ u.regs.rbx = context s ∧
    u.regs.rbp = events s ∧ u.regs.r12 = n ∧
    u.regs.r13 = d ∧ u.regs.r14 = err

end Libp2p.ShellFlush.X86_64.Windows
