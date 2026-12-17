import Models.StreamFreeX86_64Segments

namespace Libp2p.StreamFree.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def spills (b : Word) (s : Cpu) (q : Request) :=
  let f := link s-24
  let m := write (saved s) (link s) (b+18)
  write (write m (f+8) (ptr s)) (f+16) (ptr s+slot q)
def marshal (b : Word) (s : Cpu) (m : Mem) (off : Word) :=
  write (write m (link s-24) off) (link s-32) (b-73904+50)
def queued (b : Word) (s : Cpu) (q : Request) :=
  StreamReset.reference write (marshal b s) (ptr s) q.reset q.reset.nodes (spills b s q)
def freed (b : Word) (s : Cpu) (q : Request) :=
  HeapFree.expected write (ptr s) q.rpc (write (queued b s q) (link s) (b+36))
def released (b : Word) (s : Cpu) (q : Request) :=
  HeapFree.expected write (ptr s) q.proposals (write (freed b s q) (link s) (b+54))
def retired (b : Word) (s : Cpu) (q : Request) :=
  retire write (ptr s) q (released b s q)
def unlinked (b : Word) (s : Cpu) (q : Request) :=
  unlink write (ptr s) q (retired b s q)
def detached (b : Word) (s : Cpu) (q : Request) :=
  detach write (ptr s) q (unlinked b s q)
def result (b : Word) (s : Cpu) (q : Request) :=
  reference write (marshal b s) (fun m => write m (link s) (b+36)) (fun m => write m (link s) (b+54)) (ptr s) q (spills b s q)

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

def QueueArgs (b : Word) (s u : Cpu) (_q : Request) :=
  AtCall s u (b-73904) (b+18) (ptr s) (arg s) (write (saved s) (link s) (b+18))
def RpcArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-110304) (b+36) (ptr s) (arg s+8) (write (queued b s q) (link s) (b+36))
def ProposalsArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-110304) (b+54) (ptr s) (arg s+16) (write (freed b s q) (link s) (b+54))

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 110304 ≤ b.toNat ∧ b.toNat + 282 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 64 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  cReset : canonical (b-73904) = true
  cFree : canonical (b-110304) = true
  cOwner : canonical (b+133) = true
  cExit : canonical (b+275) = true
  stack : ∀ i, i+8 ≤ 24 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  inputSpan : (arg s).toNat + 160 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 160 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  privateStack : ∀ a, Region (link s-32) 32 a →
    ¬scratch s a ∧ ¬Region (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 160 → r.read (arg s+word i) 8
  resetEntry : ∀ u, QueueArgs b s u q → StreamReset.X86_64.Boundary r (b-73904) u q.reset
  rpcEntry : ∀ u, RpcArgs b s u q → HeapFree.X86_64.Boundary r (b-110304) u q.rpc
  proposalsEntry : ∀ u, ProposalsArgs b s u q → HeapFree.X86_64.Boundary r (b-110304) u q.proposals

inductive Block where
  | code (path : List (Fin 69))
  | reset
  | rpc
  | proposals

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .reset => QueueArgs b s u q ∧ StreamReset.X86_64.Boundary r (b-73904) u q.reset ∧
      StreamReset.X86_64.Run r (b-73904) u v q.reset
  | .rpc => RpcArgs b s u q ∧ HeapFree.X86_64.Boundary r (b-110304) u q.rpc ∧
      HeapFree.X86_64.Run r (b-110304) u v q.rpc
  | .proposals => ProposalsArgs b s u q ∧ HeapFree.X86_64.Boundary r (b-110304) u q.proposals ∧
      HeapFree.X86_64.Run r (b-110304) u v q.proposals

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks


def finish (q : Request) : List Block :=
  if word (gossip q) = 0 then [.code exitPath] else [.code gossipPath,.code exitPath]
def update (q : Request) : List Block := .code ownerPath :: finish q
def detachPath (q : Request) : List Block :=
  if word (right q) = 0 then update q else .code nextPath :: update q
def route (q : Request) : List Block :=
  .code startPath :: .reset :: .code rpcPath :: .rpc :: .code propsPath :: .proposals ::
    .code restorePath :: detachPath q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

def Agrees (b : Word) (s t : Cpu) (q : Request) :=
  t.regs.rax = 0 ∧ t.mem = result b s q

end Libp2p.StreamFree.X86_64
