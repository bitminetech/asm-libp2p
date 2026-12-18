import Models.ShellBindX86_64LinuxService
import Models.ShellBindX86_64LinuxConverted

import Models.ShellBindX86_64LinuxEncoded
namespace Libp2p.ShellBind.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


structure Grants (r : Rights) (s : Cpu) (_q : Request) : Prop where
  nativeRead : r.read (desc s) 32
  nativeWrite : r.write (desc s) 128
  capacityRead : r.read (desc s+128) 4
  capacityWrite : r.write (desc s+128) 4

def rejected (value : Word) := 2^63 ≤ (value).toNat

/-- A successful getsockname fills the supplied address and length.
    Call-clobbered registers and ignored option results are unrestricted. -/
structure Reply (s : Cpu) (_q : Request) (name : Bool) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = u.rip + 2
  stack : v.regs.rsp = u.regs.rsp
  keep : Kept u v
  changes : ∀ x, (name = true → ¬Region (desc s) 132 x) →
    v.mem.read x = u.mem.read x
  length : name = true → ¬rejected (v.regs.rax) → (sourceValue s v.mem).extent.toNat ≤ 128

def Payload (s : Cpu) (origin m : Mem) :=
  ∀ j < 32, m.read (desc s+word j) = origin.read (desc s+word j)

structure OpenSocketCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (u : Cpu) : Prop where
  native : Native r 106 b (openSocketPC b) (openSocketRet b) u
  arg0 : u.regs.rdi = family .linux q
  arg1 : u.regs.rsi = 526338
  arg2 : u.regs.rdx = 0
  arg3 : u.regs.rax = 41

def DoOpenSocket (r : Rights) (b : Word) (s : Cpu) (q : Request) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (openSocketTrace b s) u ∧ OpenSocketCall r b s q u ∧
    ∀ t, Reply s q false u t → next t

structure V6Call (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (u : Cpu) : Prop where
  native : Native r 170 b (v6PC b) (v6Ret b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = 41
  arg2 : u.regs.rdx = 26
  arg3 : u.regs.r10 = frame s+200
  arg4 : u.regs.r8 = 4
  arg5 : u.regs.rax = 54
  enabled : u.mem.readSize .q (frame s+200) = 1
  readable : r.read (frame s+200) 8

def DoV6 (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (v6Trace b s) u ∧ V6Call r b s q fd u ∧
    ∀ t, Reply s q false u t → next t

structure RecvBufCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (u : Cpu) : Prop where
  native : Native r 216 b (recvBufPC b) (recvBufRet b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = 1
  arg2 : u.regs.rdx = 8
  arg3 : u.regs.r10 = frame s+200
  arg4 : u.regs.r8 = 4
  arg5 : u.regs.rax = 54
  enabled : u.mem.readSize .q (frame s+200) = 4194304
  readable : r.read (frame s+200) 8

def DoRecvBuf (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (recvBufTrace b s) u ∧ RecvBufCall r b s q fd u ∧
    ∀ t, Reply s q false u t → next t

structure SendBufCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (u : Cpu) : Prop where
  native : Native r 262 b (sendBufPC b) (sendBufRet b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = 1
  arg2 : u.regs.rdx = 7
  arg3 : u.regs.r10 = frame s+200
  arg4 : u.regs.r8 = 4
  arg5 : u.regs.rax = 54
  enabled : u.mem.readSize .q (frame s+200) = 4194304
  readable : r.read (frame s+200) 8

def DoSendBuf (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (sendBufTrace b s) u ∧ SendBufCall r b s q fd u ∧
    ∀ t, Reply s q false u t → next t

structure BindSocketCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (origin : Mem) (u : Cpu) : Prop where
  native : Native r 306 b (bindSocketPC b) (bindSocketRet b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = desc s
  arg2 : u.regs.rdx = ShellSockaddr.resultLength q.address
  arg3 : u.regs.rax = 49
  supplied : Payload s origin u.mem
  nativeRead : r.read (desc s) 32

def DoBindSocket (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (origin : Mem) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (bindSocketTrace b s) u ∧ BindSocketCall r b s q fd origin u ∧
    ∀ t, Reply s q false u t → next t

structure LocalNameCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (u : Cpu) : Prop where
  native : Native r 346 b (localNamePC b) (localNameRet b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = desc s
  arg2 : u.regs.rdx = desc s+128
  arg3 : u.regs.rax = 51
  supplied : u.mem.readSize .q (desc s+128) = 128
  nativeWrite : r.write (desc s) 128
  capacityRead : r.read (desc s+128) 4
  capacityWrite : r.write (desc s+128) 4

def DoLocalName (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (localNameTrace b s) u ∧ LocalNameCall r b s q fd u ∧
    ∀ t, Reply s q true u t → next t

structure CloseSocketCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (err : Word) (u : Cpu) : Prop where
  native : Native r 422 b (closeSocketPC b) (closeSocketRet b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rax = 3
  captured : u.regs.r15 = err

def DoCloseSocket (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (err : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (closeSocketTrace b s) u ∧ CloseSocketCall r b s q fd err u ∧
    ∀ t, Reply s q false u t → next t

end Libp2p.ShellBind.X86_64.Linux
