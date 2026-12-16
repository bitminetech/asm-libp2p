import Models.OnPartialScoreX86_64Segments

namespace Libp2p.OnPartialScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def indexed (s : Cpu) (q : Request) := write (saved s) (frame s+24) (peer q)
def searching (b : Word) (s : Cpu) (q : Request) := write (indexed s q) (link s) (b+94)
def located (b : Word) (s : Cpu) (q : Request) := write (searching b s q) (frame s+32) (topic q)
def prepared (b : Word) (s : Cpu) (q : Request) := write (located b s q) (frame s+40) 1
def accepted (b : Word) (s : Cpu) (q : Request) := write (prepared b s q) (link s) (b+146)
def rejected (b : Word) (s : Cpu) (q : Request) := write (prepared b s q) (link s) (b+153)

def findRights (r : Rights) : TopicFind.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 43792 ≤ b.toNat ∧ b.toNat + 2304 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 160 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  cQuit : canonical (b+153) = true
  cReject : canonical (b+148) = true
  cFind : canonical (b-43792) = true
  cOk : canonical (b-13408) = true
  cBad : canonical (b+2016) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + 288 ≤ 2^64
  stateSpan : (ptr s).toNat + q.key.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 288 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.key.extent a
  stateRights : ∀ i, i+8 ≤ q.key.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  handleR : r.read (arg s+272) 8
  decisionR : r.read (arg s+280) 8
  startFieldR : r.read (ptr s+1328) 8
  countR : r.read (ptr s+1336) 8
  peerRowR : index q < q.peers.count → r.read (peerAddr (ptr s) q) 8
  rounding : mxcsrRC s.mxcsr = 0
  gradual : s.mxcsr &&& 0x8040#32 = 0
  masked : (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32
  findEntry : connected q → ∀ u,
    AtCall s u (b-43792) (b+94) (ptr s) (arg s) (searching b s q) →
    out u = frame s+32 → TopicFind.X86_64.Boundary (findRights r) (b-43792) u q.key
  acceptEntry : connected q → found q → accept q → ScoreDelivery.Valid (delivery q) → ∀ u,
    AtCall s u (b-13408) (b+146) (ptr s) (frame s+24) (accepted b s q) →
    ScoreDelivery.X86_64.Boundary r (b-13408) u (delivery q)
  rejectEntry : connected q → found q → ¬accept q → ScoreInvalid.Valid (reject q) → ∀ u,
    AtCall s u (b+2016) (b+153) (ptr s) (frame s+24) (rejected b s q) →
    ScoreInvalid.X86_64.Boundary r (b+2016) u (reject q)

inductive Block where
  | code (path : List (Fin 36))
  | find
  | deliver
  | invalid

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .find => ptr u = ptr s ∧ arg u = arg s ∧ out u = frame s+32 ∧ u.regs.rsp = link s ∧
      TopicFind.X86_64.Boundary (findRights r) (b-43792) u q.key ∧ TopicFind.X86_64.Run (findRights r) (b-43792) u v q.key
  | .deliver => connected q ∧ found q ∧ accept q ∧ ptr u = ptr s ∧ arg u = frame s+24 ∧ u.regs.rsp = link s ∧
      ScoreDelivery.X86_64.Boundary r (b-13408) u (delivery q) ∧ ScoreDelivery.X86_64.Execution r (b-13408) u v (delivery q)
  | .invalid => connected q ∧ found q ∧ ¬accept q ∧ ptr u = ptr s ∧ arg u = frame s+24 ∧ u.regs.rsp = link s ∧
      ScoreInvalid.X86_64.Boundary r (b+2016) u (reject q) ∧ ScoreInvalid.X86_64.Execution r (b+2016) u v (reject q)

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

def finish : List Block := [.code exitPath]
def scored (q : Request) : List Block := .code preparePath ::
  if accept q then .code deliverPath :: .deliver :: .code resumePath :: finish
  else .code invalidPath :: .invalid :: finish
def searched (q : Request) : List Block := .code findPath :: .find :: .code inspectPath ::
  if found q then scored q else finish
def checked (q : Request) : List Block := .code checkPath ::
  if connected q then searched q else finish
def route (q : Request) : List Block := .code startPath ::
  if index q < q.peers.count then checked q else finish

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

def nextFlags (s : Cpu) (q : Request) :=
  if connected q ∧ found q then
    if accept q then ScoreDelivery.flags .x86_64 ScoreDelivery.X86_64.raiseBits (delivery q) s.mxcsr
    else if ScoreInvalid.active (reject q) then
      s.mxcsr ||| BehaviourPenalty.X86_64.stickyBits (ScoreInvalid.increment .x86_64 (reject q)).2
    else s.mxcsr
  else s.mxcsr

def Vectors (s t : Cpu) :=
  ∀ j : XmmReg, j ≠ .x0 → j ≠ .x1 → j ≠ .x2 → j ≠ .x3 →
    t.getXmm j = s.getXmm j

def Retained (s t : Cpu) :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.mmx = s.mmx ∧ Vectors s t

def ABI (s t : Cpu) :=
  t.rip = ret s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp+8 ∧ Retained s t

def result (s : Cpu) (q : Request) := reference .x86_64 write (ptr s) q s.mem

def Agrees (s t : Cpu) (q : Request) :=
  t.mxcsr = nextFlags s q ∧ t.regs.rax = 0 ∧
  ∀ y, ¬scratch s y → Mem.read t.mem y = Mem.read (result s q) y

end Libp2p.OnPartialScore.X86_64
