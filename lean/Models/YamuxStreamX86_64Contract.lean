import Models.YamuxStreamX86_64Segments

namespace Libp2p.YamuxStream.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def connected (s : Cpu) (q : Request) := write (saved s) (frame s+48) (ptr s+conn q)
def queried (s : Cpu) (q : Request) := write (connected s q) (frame s+24) q.stream.head
def ticket (s : Cpu) (q : Request) := write (queried s q) (frame s+32) q.stream.wire
def prepared (s : Cpu) (q : Request) := write (ticket s q) (frame s+40) q.side
def initial (b : Word) (s : Cpu) (q : Request) := write (prepared s q) (link s) (b+69)
def found (b : Word) (s : Cpu) (q : Request) := write (initial b s q) (out s) (lookup q q.side)
def switched (b : Word) (s : Cpu) (q : Request) := write (found b s q) (frame s+40) 0
def again (b : Word) (s : Cpu) (q : Request) := write (switched b s q) (link s) (b+119)
def incremented (b : Word) (s : Cpu) (q : Request) := write (found b s q) (frame s+56) (q.backlog+1)
def requested (b : Word) (s : Cpu) (q : Request) := write (incremented b s q) (frame s+24) (conn q)
def creating (b : Word) (s : Cpu) (q : Request) := write (requested b s q) (link s) (b+206)
def resetting (b : Word) (s : Cpu) (m : Mem) := write (m) (link s) (b+275)

def findRights (r : Rights) : MuxFind.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m

def MakeEntry (b : Word) (s : Cpu) (q : Request) (u : Cpu) :=
  AtCall s u (b-8208) (b+206) (ptr s) (frame s+24) (creating b s q) ∧ out u = out s

def ResetInput (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  (256 ≤ q.backlog.toNat ∧ m = found b s q) ∨
  (q.backlog.toNat < 256 ∧ StreamNew.slot q.stream = 0 ∧
    ∃ u, MakeEntry b s q u ∧ m = StreamNew.X86_64.result (b-8208) u q.stream)

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 40048 ≤ b.toNat ∧ b.toNat + 291 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 160 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  c124 : canonical (b+124) = true
  c253 : canonical (b+253) = true
  c277 : canonical (b+277) = true
  c284 : canonical (b+284) = true
  cFind : canonical (b-976) = true
  cNew : canonical (b-8208) = true
  cRst : canonical (b-896) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + 24 ≤ 2^64
  stateSpan : (ptr s).toNat + q.stream.extent ≤ 2^64
  actionSpan : (out s).toNat + 8 ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 24 a ∧ ¬Region s.regs.rsp 8 a
  buffers : ∀ a, Region (ptr s) q.stream.extent a → ¬Region (out s) 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.stream.extent a ∧ ¬Region (out s) 8 a
  stateRights : ∀ i, i+8 ≤ q.stream.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  localR : r.read (arg s+16) 8
  flagsR : r.read (arg s) 8
  timeR : r.read (arg s+8) 8
  resultRights : r.read (out s) 8 ∧ r.write (out s) 8
  firstEntry : ∀ u, AtCall s u (b-976) (b+69) (ptr s) (frame s+24) (initial b s q) →
    out u = out s → MuxFind.X86_64.Boundary (findRights r) (b-976) u (query q q.side)
  otherEntry : q.side ≠ 0 → lookup q q.side = 0 → ∀ u,
    AtCall s u (b-976) (b+119) (ptr s) (frame s+24) (again b s q) →
    out u = out s → MuxFind.X86_64.Boundary (findRights r) (b-976) u (query q 0)
  makeEntry : q.side = 0 → lookup q q.side = 0 → peerID q = true → q.backlog.toNat < 256 →
    ∀ u, MakeEntry b s q u → StreamNew.X86_64.Boundary r (b-8208) u q.stream
  resetEntry : q.side = 0 → lookup q q.side = 0 → peerID q = true →
    ∀ m, ResetInput b s q m → ∀ u,
    AtCall s u (b-896) (b+275) (ptr s+conn q+1632) (frame s+32) (resetting b s m) →
    MuxRst.X86_64.Entry (b-896) u q.resets (q.stream.wire.setWidth 32)

inductive Block where
  | code (path : List (Fin 65))
  | find (side : Word)
  | create
  | reset

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .find side => ptr u = ptr s ∧ arg u = frame s+24 ∧ out u = out s ∧ u.regs.rsp = link s ∧
      MuxFind.X86_64.Boundary (findRights r) (b-976) u (query q side) ∧
      MuxFind.X86_64.Run (findRights r) (b-976) u v (query q side)
  | .create => ptr u = ptr s ∧ arg u = frame s+24 ∧ out u = out s ∧ u.regs.rsp = link s ∧
      StreamNew.X86_64.Boundary r (b-8208) u q.stream ∧
      StreamNew.X86_64.Run r (b-8208) u v q.stream
  | .reset => ptr u = ptr s+conn q+1632 ∧ arg u = frame s+32 ∧ u.regs.rsp = link s ∧
      MuxRst.X86_64.Entry (b-896) u q.resets (q.stream.wire.setWidth 32) ∧
      MuxRst.X86_64.Run (b-896) u q.resets v

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

def finish : List Block := [.code exitPath]
def rejected : List Block := .code rejectPath :: finish
def queued : List Block := .code resetPath :: .reset :: .code resumeResetPath :: finish
def opened (q : Request) : List Block := .code makePath :: .create :: .code testNewPath ::
  if StreamNew.slot q.stream = 0 then queued else .code ackPath :: finish
def admitted (q : Request) : List Block := .code backlogPath ::
  if 256 ≤ q.backlog.toNat then queued else opened q
def uniqueSyn (q : Request) : List Block := .code parityPath ::
  if peerID q then admitted q else rejected
def incoming (q : Request) : List Block := .code duplicatePath ::
  if lookup q q.side = 0 then uniqueSyn q else rejected
def ordinary (q : Request) : List Block := .code checkPath ::
  if lookup q q.side = 0 then .code otherPath :: .find 0 :: .code resumeOtherPath :: finish else finish
def route (q : Request) : List Block := .code firstPath :: .find q.side :: .code branchPath ::
  if q.side = 0 then incoming q else ordinary q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

end Libp2p.YamuxStream.X86_64
