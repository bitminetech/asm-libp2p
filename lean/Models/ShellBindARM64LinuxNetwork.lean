import Models.ShellBindARM64LinuxService
import Models.ShellBindARM64LinuxConverted

import Models.ShellBindARM64LinuxEncoded
namespace Libp2p.ShellBind.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


structure Grants (s : State) (_q : Request) : Prop where
  nativeRead : s.mem.canRead (desc s) 32 = true
  nativeWrite : s.mem.canWrite (desc s) 128 = true
  capacityRead : s.mem.canRead (desc s+128) 4 = true
  capacityWrite : s.mem.canWrite (desc s+128) 4 = true

def rejected (value : Word) := 2^63 ≤ (value).toNat

/-- A successful getsockname fills the supplied address and length.
    Call-clobbered registers and ignored option results are unrestricted. -/
structure Reply (s : State) (_q : Request) (name : Bool) (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.pc + 4
  stack : v.sp = u.sp
  keep : Kept u v
  perms : ∀ x, v.mem.perm x = u.mem.perm x
  readable : ∀ x n, u.mem.canRead x n = true → v.mem.canRead x n = true
  writable : ∀ x n, v.mem.canWrite x n = u.mem.canWrite x n
  changes : ∀ x, (name = true → ¬Contains (desc s) 132 x) →
    v.mem.cells x = u.mem.cells x
  length : name = true → ¬rejected (v.readReg64 .x0) → (sourceValue s v.mem).extent.toNat ≤ 128

def Payload (s : State) (origin m : Memory) :=
  ∀ j < 32, m.cells (desc s+word j) = origin.cells (desc s+word j)

structure OpenSocketCall (b : Word) (s : State) (q : Request) (u : State) : Prop where
  native : Native b (openSocketPC b) (openSocketRet b) u
  arg0 : u.readReg64 .x0 = family .linux q
  arg1 : u.readReg64 .x1 = 526338
  arg2 : u.readReg64 (.gpr 2) = 0
  arg3 : u.readReg64 (.gpr 8) = 198

def DoOpenSocket (b : Word) (s : State) (q : Request) (v : State) (next : State → Prop) :=
  ∃ u, Single b v (openSocketTrace b s) u ∧ OpenSocketCall b s q u ∧
    ∀ t, Reply s q false u t → next t

structure V6Call (b : Word) (s : State) (q : Request) (fd : Word) (u : State) : Prop where
  native : Native b (v6PC b) (v6Ret b) u
  arg0 : u.readReg64 .x0 = fd
  arg1 : u.readReg64 .x1 = 41
  arg2 : u.readReg64 (.gpr 2) = 26
  arg3 : u.readReg64 (.gpr 3) = frame s+200
  arg4 : u.readReg64 (.gpr 4) = 4
  arg5 : u.readReg64 (.gpr 8) = 208
  enabled : u.mem.read64 (frame s+200) = 1
  readable : u.mem.canRead (frame s+200) 8 = true

def DoV6 (b : Word) (s : State) (q : Request) (fd : Word) (v : State) (next : State → Prop) :=
  ∃ u, Single b v (v6Trace b s) u ∧ V6Call b s q fd u ∧
    ∀ t, Reply s q false u t → next t

structure RecvBufCall (b : Word) (s : State) (q : Request) (fd : Word) (u : State) : Prop where
  native : Native b (recvBufPC b) (recvBufRet b) u
  arg0 : u.readReg64 .x0 = fd
  arg1 : u.readReg64 .x1 = 1
  arg2 : u.readReg64 (.gpr 2) = 8
  arg3 : u.readReg64 (.gpr 3) = frame s+200
  arg4 : u.readReg64 (.gpr 4) = 4
  arg5 : u.readReg64 (.gpr 8) = 208
  enabled : u.mem.read64 (frame s+200) = 4194304
  readable : u.mem.canRead (frame s+200) 8 = true

def DoRecvBuf (b : Word) (s : State) (q : Request) (fd : Word) (v : State) (next : State → Prop) :=
  ∃ u, Single b v (recvBufTrace b s) u ∧ RecvBufCall b s q fd u ∧
    ∀ t, Reply s q false u t → next t

structure SendBufCall (b : Word) (s : State) (q : Request) (fd : Word) (u : State) : Prop where
  native : Native b (sendBufPC b) (sendBufRet b) u
  arg0 : u.readReg64 .x0 = fd
  arg1 : u.readReg64 .x1 = 1
  arg2 : u.readReg64 (.gpr 2) = 7
  arg3 : u.readReg64 (.gpr 3) = frame s+200
  arg4 : u.readReg64 (.gpr 4) = 4
  arg5 : u.readReg64 (.gpr 8) = 208
  enabled : u.mem.read64 (frame s+200) = 4194304
  readable : u.mem.canRead (frame s+200) 8 = true

def DoSendBuf (b : Word) (s : State) (q : Request) (fd : Word) (v : State) (next : State → Prop) :=
  ∃ u, Single b v (sendBufTrace b s) u ∧ SendBufCall b s q fd u ∧
    ∀ t, Reply s q false u t → next t

structure BindSocketCall (b : Word) (s : State) (q : Request) (fd : Word) (origin : Memory) (u : State) : Prop where
  native : Native b (bindSocketPC b) (bindSocketRet b) u
  arg0 : u.readReg64 .x0 = fd
  arg1 : u.readReg64 .x1 = desc s
  arg2 : u.readReg64 (.gpr 2) = ShellSockaddr.resultLength q.address
  arg3 : u.readReg64 (.gpr 8) = 200
  supplied : Payload s origin u.mem
  nativeRead : u.mem.canRead (desc s) 32 = true

def DoBindSocket (b : Word) (s : State) (q : Request) (fd : Word) (origin : Memory) (v : State) (next : State → Prop) :=
  ∃ u, Single b v (bindSocketTrace b s) u ∧ BindSocketCall b s q fd origin u ∧
    ∀ t, Reply s q false u t → next t

structure LocalNameCall (b : Word) (s : State) (q : Request) (fd : Word) (u : State) : Prop where
  native : Native b (localNamePC b) (localNameRet b) u
  arg0 : u.readReg64 .x0 = fd
  arg1 : u.readReg64 .x1 = desc s
  arg2 : u.readReg64 (.gpr 2) = desc s+128
  arg3 : u.readReg64 (.gpr 8) = 204
  supplied : u.mem.read64 (desc s+128) = 128
  nativeWrite : u.mem.canWrite (desc s) 128 = true
  capacityRead : u.mem.canRead (desc s+128) 4 = true
  capacityWrite : u.mem.canWrite (desc s+128) 4 = true

def DoLocalName (b : Word) (s : State) (q : Request) (fd : Word) (v : State) (next : State → Prop) :=
  ∃ u, Single b v (localNameTrace b s) u ∧ LocalNameCall b s q fd u ∧
    ∀ t, Reply s q true u t → next t

structure CloseSocketCall (b : Word) (s : State) (q : Request) (fd : Word) (err : Word) (u : State) : Prop where
  native : Native b (closeSocketPC b) (closeSocketRet b) u
  arg0 : u.readReg64 .x0 = fd
  arg1 : u.readReg64 (.gpr 8) = 57
  captured : u.readReg64 (.gpr 23) = err

def DoCloseSocket (b : Word) (s : State) (q : Request) (fd : Word) (err : Word) (v : State) (next : State → Prop) :=
  ∃ u, Single b v (closeSocketTrace b s) u ∧ CloseSocketCall b s q fd err u ∧
    ∀ t, Reply s q false u t → next t

end Libp2p.ShellBind.ARM64.Linux
