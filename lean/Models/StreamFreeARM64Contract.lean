import Models.StreamFreeARM64Segments

namespace Libp2p.StreamFree.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def spills (b : Word) (s : State) (q : Request) :=
  let f := frame s-48
  let m := ((saved s).write64 f (frame s)).write64 (f+8) (b+20)
  (m.write64 (f+16) (ptr s)).write64 (f+32) (ptr s+slot q)
def marshal (s : State) (m : Memory) (off : Word) := m.write64 (frame s-48+24) off
def queued (b : Word) (s : State) (q : Request) :=
  StreamReset.reference Memory.write64 (marshal s) (ptr s) q.reset q.reset.nodes (spills b s q)
def freed (b : Word) (s : State) (q : Request) :=
  HeapFree.expected Memory.write64 (ptr s) q.rpc (queued b s q)
def released (b : Word) (s : State) (q : Request) :=
  HeapFree.expected Memory.write64 (ptr s) q.proposals (freed b s q)
def retired (b : Word) (s : State) (q : Request) :=
  retire Memory.write64 (ptr s) q (released b s q)
def unlinked (b : Word) (s : State) (q : Request) :=
  unlink Memory.write64 (ptr s) q (retired b s q)
def detached (b : Word) (s : State) (q : Request) :=
  detach Memory.write64 (ptr s) q (unlinked b s q)
def result (b : Word) (s : State) (q : Request) :=
  reference Memory.write64 (marshal s) id id (ptr s) q (spills b s q)

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  fp : t.readReg64 .x29 = frame s
  mem : t.mem = m

def QueueArgs (b : Word) (s u : State) (_q : Request) :=
  AtCall s u (b-68208) (b+20) (ptr s) (arg s) (saved s)
def RpcArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-103680) (b+36) (ptr s) (arg s+8) (queued b s q)
def ProposalsArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-103680) (b+52) (ptr s) (arg s+16) (freed b s q)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 103680 ≤ b.toNat ∧ b.toNat + 272 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 80 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 68, s.readReg64 .lr ≠ b+word (4 * i.val)
  inputSpan : (arg s).toNat + 160 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 272 a ∧ ¬Contains (arg s) 160 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  privateStack : ∀ a, Contains (frame s-48) 48 a →
    ¬scratch s a ∧ ¬Contains (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 160 → s.mem.canRead (arg s+word i) 8 = true
  resetEntry : ∀ u, QueueArgs b s u q → StreamReset.ARM64.CallBoundary (b-68208) u q.reset
  rpcEntry : ∀ u, RpcArgs b s u q → HeapFree.ARM64.CallBoundary (b-103680) u q.rpc
  proposalsEntry : ∀ u, ProposalsArgs b s u q → HeapFree.ARM64.CallBoundary (b-103680) u q.proposals

inductive Block where
  | code (path : List (Fin 68))
  | reset
  | rpc
  | proposals

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .reset => QueueArgs b s u q ∧ StreamReset.ARM64.CallBoundary (b-68208) u q.reset ∧
      StreamReset.ARM64.Run (b-68208) u v q.reset
  | .rpc => RpcArgs b s u q ∧ HeapFree.ARM64.CallBoundary (b-103680) u q.rpc ∧
      HeapFree.ARM64.Run (b-103680) u v q.rpc
  | .proposals => ProposalsArgs b s u q ∧ HeapFree.ARM64.CallBoundary (b-103680) u q.proposals ∧
      HeapFree.ARM64.Run (b-103680) u v q.proposals

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks


def finish (q : Request) : List Block :=
  if word (gossip q) = 0 then [.code exitPath] else [.code gossipPath,.code exitPath]
def update (q : Request) : List Block := .code ownerPath :: finish q
def detachPath (q : Request) : List Block :=
  if word (right q) = 0 then update q else .code nextPath :: update q
def route (q : Request) : List Block :=
  .code startPath :: .reset :: .code rpcPath :: .rpc :: .code propsPath :: .proposals ::
    .code restorePath :: detachPath q

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

def Agrees (b : Word) (s t : State) (q : Request) :=
  ptr t = 0 ∧ t.mem = result b s q

end Libp2p.StreamFree.ARM64
