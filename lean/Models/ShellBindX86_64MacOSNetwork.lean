import Models.ShellBindX86_64MacOSService
import Models.ShellBindX86_64MacOSConverted

import Models.ShellBindX86_64MacOSEncoded
namespace Libp2p.ShellBind.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


structure Grants (r : Rights) (s : Cpu) (q : Request) : Prop where
  nativeRead : r.read (desc s) 32
  nativeWrite : r.write (desc s) 128
  capacityRead : r.read (desc s+128) 4
  capacityWrite : r.write (desc s+128) 4
  tls : r.read q.errnoCell 4

def rejected (value : Word) := (value) &&& 4294967295#64 ≠ 0

/-- A successful getsockname fills the supplied address and length.
    Call-clobbered registers and ignored option results are unrestricted. -/
structure Reply (s : Cpu) (q : Request) (name : Bool) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  changes : ∀ x, (name = true → ¬Region (desc s) 132 x) →
    ¬Region q.errnoCell 4 x → v.mem.read x = u.mem.read x
  length : name = true → ¬rejected (v.regs.rax) → (sourceValue s v.mem).extent.toNat ≤ 128

def Payload (s : Cpu) (origin m : Mem) :=
  ∀ j < 32, m.read (desc s+word j) = origin.read (desc s+word j)

structure V6Call (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (u : Cpu) : Prop where
  native : Native r b (v6PC b) (v6Ret b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = 41
  arg2 : u.regs.rdx = 27
  arg3 : u.regs.rcx = frame s+200
  arg4 : u.regs.r8 = 4
  enabled : u.mem.readSize .q (frame s+200) = 1
  readable : r.read (frame s+200) 8

def DoV6 (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (v6Trace b s) u ∧ V6Call r b s q fd u ∧
    ∀ t, Reply s q false u t → next t

structure RecvBufCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (u : Cpu) : Prop where
  native : Native r b (recvBufPC b) (recvBufRet b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = 65535
  arg2 : u.regs.rdx = 4098
  arg3 : u.regs.rcx = frame s+200
  arg4 : u.regs.r8 = 4
  enabled : u.mem.readSize .q (frame s+200) = 4194304
  readable : r.read (frame s+200) 8

def DoRecvBuf (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (recvBufTrace b s) u ∧ RecvBufCall r b s q fd u ∧
    ∀ t, Reply s q false u t → next t

structure SendBufCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (u : Cpu) : Prop where
  native : Native r b (sendBufPC b) (sendBufRet b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = 65535
  arg2 : u.regs.rdx = 4097
  arg3 : u.regs.rcx = frame s+200
  arg4 : u.regs.r8 = 4
  enabled : u.mem.readSize .q (frame s+200) = 4194304
  readable : r.read (frame s+200) 8

def DoSendBuf (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (sendBufTrace b s) u ∧ SendBufCall r b s q fd u ∧
    ∀ t, Reply s q false u t → next t

structure BindSocketCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (origin : Mem) (u : Cpu) : Prop where
  native : Native r b (bindSocketPC b) (bindSocketRet b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = desc s
  arg2 : u.regs.rdx = ShellSockaddr.resultLength q.address
  supplied : Payload s origin u.mem
  nativeRead : r.read (desc s) 32

def DoBindSocket (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (origin : Mem) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (bindSocketTrace b s) u ∧ BindSocketCall r b s q fd origin u ∧
    ∀ t, Reply s q false u t → next t

structure LocalNameCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (u : Cpu) : Prop where
  native : Native r b (localNamePC b) (localNameRet b) u
  arg0 : u.regs.rdi = fd
  arg1 : u.regs.rsi = desc s
  arg2 : u.regs.rdx = desc s+128
  supplied : u.mem.readSize .q (desc s+128) = 128
  nativeWrite : r.write (desc s) 128
  capacityRead : r.read (desc s+128) 4
  capacityWrite : r.write (desc s+128) 4

def DoLocalName (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (localNameTrace b s) u ∧ LocalNameCall r b s q fd u ∧
    ∀ t, Reply s q true u t → next t

structure LastErrorCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (u : Cpu) : Prop where
  native : Native r b (lastErrorPC b) (lastErrorRet b) u

def DoLastError (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (lastErrorTrace b s) u ∧ LastErrorCall r b s q fd u ∧
    ∀ t, Reply s q false u t → t.regs.rax = q.errnoCell → next t

structure CloseSocketCall (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (err : Word) (u : Cpu) : Prop where
  native : Native r b (closeSocketPC b) (closeSocketRet b) u
  arg0 : u.regs.rdi = fd
  captured : u.regs.r15 = err

def DoCloseSocket (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (err : Word) (v : Cpu) (next : Cpu → Prop) :=
  ∃ u, Single r b v (closeSocketTrace b s q.errnoCell) u ∧ CloseSocketCall r b s q fd err u ∧
    ∀ t, Reply s q false u t → next t

end Libp2p.ShellBind.X86_64.MacOS
