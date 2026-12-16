import Models.YamuxStreamARM64Segments

namespace Libp2p.YamuxStream.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def connected (s : State) (q : Request) := Memory.write64 (saved s) (frame s+64) (ptr s+conn q)
def queried (s : State) (q : Request) := Memory.write64 (connected s q) (frame s+40) q.stream.head
def ticket (s : State) (q : Request) := Memory.write64 (queried s q) (frame s+48) q.stream.wire
def prepared (s : State) (q : Request) := Memory.write64 (ticket s q) (frame s+56) q.side
def initial (s : State) (q : Request) := prepared s q
def found (s : State) (q : Request) := Memory.write64 (initial s q) (out s) (lookup q q.side)
def switched (s : State) (q : Request) := Memory.write64 (found s q) (frame s+56) 0
def again (s : State) (q : Request) := switched s q
def incremented (s : State) (q : Request) := Memory.write64 (found s q) (frame s+72) (q.backlog+1)
def requested (s : State) (q : Request) := Memory.write64 (incremented s q) (frame s+40) (conn q)
def creating (s : State) (q : Request) := requested s q
def resetting  (m : Memory) := m

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m

def MakeEntry (b : Word) (s : State) (q : Request) (u : State) :=
  AtCall s u (b-8048) (b+172) (ptr s) (frame s+40) (creating s q) ∧ out u = out s

def ResetInput (b : Word) (s : State) (q : Request) (m : Memory) :=
  (256 ≤ q.backlog.toNat ∧ m = found s q) ∨
  (q.backlog.toNat < 256 ∧ StreamNew.slot q.stream = 0 ∧
    ∃ u, MakeEntry b s q u ∧ m = StreamNew.ARM64.result u q.stream)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 38832 ≤ b.toNat ∧ b.toNat + 256 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 160 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 80 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 64, s.readReg64 .lr ≠ b+word (4 * i.val)
  eventSpan : (arg s).toNat + 24 ≤ 2^64
  stateSpan : (ptr s).toNat + q.stream.extent ≤ 2^64
  actionSpan : (out s).toNat + 8 ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 256 a ∧ ¬Contains (arg s) 24 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  buffers : ∀ a, Contains (ptr s) q.stream.extent a → ¬Contains (out s) 8 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.stream.extent a ∧ ¬Contains (out s) 8 a
  stateRights : ∀ i, i+8 ≤ q.stream.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  localR : s.mem.canRead (arg s+16) 8 = true
  flagsR : s.mem.canRead (arg s) 8 = true
  timeR : s.mem.canRead (arg s+8) 8 = true
  resultRights : s.mem.canRead (out s) 8 = true ∧ s.mem.canWrite (out s) 8 = true
  firstEntry : ∀ u, AtCall s u (b-1008) (b+60) (ptr s) (frame s+40) (initial s q) →
    out u = out s → MuxFind.ARM64.CallBoundary (b-1008) u (query q q.side)
  otherEntry : q.side ≠ 0 → lookup q q.side = 0 → ∀ u,
    AtCall s u (b-1008) (b+96) (ptr s) (frame s+40) (again s q) →
    out u = out s → MuxFind.ARM64.CallBoundary (b-1008) u (query q 0)
  makeEntry : q.side = 0 → lookup q q.side = 0 → peerID q = true → q.backlog.toNat < 256 →
    ∀ u, MakeEntry b s q u → StreamNew.ARM64.CallBoundary (b-8048) u q.stream
  resetEntry : q.side = 0 → lookup q q.side = 0 → peerID q = true →
    ∀ m, ResetInput b s q m → ∀ u,
    AtCall s u (b-912) (b+232) (ptr s+conn q+1632) (frame s+48) (resetting m) →
    MuxRst.ARM64.Entry (b-912) u q.resets (q.stream.wire.setWidth 32)

inductive Block where
  | code (path : List (Fin 64))
  | find (side : Word)
  | create
  | reset

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .find side => ptr u = ptr s ∧ arg u = frame s+40 ∧ out u = out s ∧ u.sp = frame s ∧
      MuxFind.ARM64.CallBoundary (b-1008) u (query q side) ∧
      MuxFind.ARM64.Run (b-1008) u v (query q side)
  | .create => ptr u = ptr s ∧ arg u = frame s+40 ∧ out u = out s ∧ u.sp = frame s ∧
      StreamNew.ARM64.CallBoundary (b-8048) u q.stream ∧
      StreamNew.ARM64.Run (b-8048) u v q.stream
  | .reset => ptr u = ptr s+conn q+1632 ∧ arg u = frame s+48 ∧ u.sp = frame s ∧
      MuxRst.ARM64.Entry (b-912) u q.resets (q.stream.wire.setWidth 32) ∧
      MuxRst.ARM64.Run (b-912) u q.resets v

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks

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

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

end Libp2p.YamuxStream.ARM64
