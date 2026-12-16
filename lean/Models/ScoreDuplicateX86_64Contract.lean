import Models.ScoreDuplicateX86_64Segments

namespace Libp2p.ScoreDuplicate.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def indexed (s : Cpu) (q : Request) := write (saved s) (frame s+24) (word q.peer)
def located (s : Cpu) (q : Request) := write (indexed s q) (frame s+32) (word q.topic)
def prepared (s : Cpu) (q : Request) (v : Word) := write (located s q) (frame s+40) v
def accepted (b : Word) (s : Cpu) (q : Request) := write (prepared s q 0) (link s) (b+127)
def rejected (b : Word) (s : Cpu) (q : Request) := write (prepared s q 1) (link s) (b+158)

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
  extent : 240 ≤ b.toNat ∧ b.toNat + 16384 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 160 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  cQuit : canonical (b+208) = true
  cReject : canonical (b+129) = true
  cPending : canonical (b+160) = true
  cOk : canonical (b-240) = true
  cBad : canonical (b+15184) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + 40 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 40 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  offsetR : r.read (arg s+24) 8
  peerR : r.read (arg s) 8
  presentR : r.read (arg s+16) 8
  countR : r.read (arg s+8) 8
  nowR : r.read (arg s+32) 8
  statusR : r.read (seenAddr (ptr s) q+48) 8
  validatedR : r.read (seenAddr (ptr s) q+56) 8
  packedR : r.read (seenAddr (ptr s) q+64) 8
  startFieldR : r.read (ptr s+1344) 8
  windowR : r.read (topicAddr (ptr s) q+416) 8
  headerW : r.write (seenAddr (ptr s) q+64) 8
  slotW : q.entries.length < 12 → r.write (slot (ptr s) q) 2
  rounding : mxcsrRC s.mxcsr = 0
  gradual : s.mxcsr &&& 0x8040#32 = 0
  masked : (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32
  acceptEntry : accept q → ScoreDelivery.Valid (delivery q) → ∀ u,
    AtCall s u (b-240) (b+127) (ptr s) (frame s+24) (accepted b s q) →
    ScoreDelivery.X86_64.Boundary r (b-240) u (delivery q)
  rejectEntry : penalize q → ScoreInvalid.Valid (reject q) → ∀ u,
    AtCall s u (b+15184) (b+158) (ptr s) (frame s+24) (rejected b s q) →
    ScoreInvalid.X86_64.Boundary r (b+15184) u (reject q)

inductive Block where
  | code (path : List (Fin 51))
  | deliver
  | invalid

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .deliver => accept q ∧ ptr u = ptr s ∧ arg u = frame s+24 ∧ u.regs.rsp = link s ∧
      ScoreDelivery.X86_64.Boundary r (b-240) u (delivery q) ∧ ScoreDelivery.X86_64.Execution r (b-240) u v (delivery q)
  | .invalid => penalize q ∧ ptr u = ptr s ∧ arg u = frame s+24 ∧ u.regs.rsp = link s ∧
      ScoreInvalid.X86_64.Boundary r (b+15184) u (reject q) ∧ ScoreInvalid.X86_64.Execution r (b+15184) u v (reject q)

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

def finish : List Block := [.code exitPath]
def delivered : List Block := [.code preparePath,.code deliverPath,.deliver,.code resumePath,.code exitPath]
def rejectedPath : List Block := [.code penaltyPath,.code invalidPath,.invalid,.code skipPath,.code exitPath]
def timed (q : Request) : List Block := .code windowPath ::
  if q.now - q.validated ≤ q.window then delivered else finish
def judged (q : Request) : List Block := .code checkPath ::
  if q.status = 2 then rejectedPath else .code statusPath ::
    if q.status = 1 then timed q else finish
def remember (q : Request) : List Block := .code pendingPath ::
  if member q = 0 then .code capacityPath ::
    (if q.entries.length < 12 then .code appendPath :: finish else finish)
  else finish
def route (q : Request) : List Block := .code beginPath :: .code readPath ::
  if q.status = 0 then remember q else judged q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

def nextFlags (s : Cpu) (q : Request) :=
  if accept q ∨ penalize q then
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

def half (m : Mem) (p : Word) (v : BitVec 16) := m.writeSize .w p (v.setWidth 64)

def result (s : Cpu) (q : Request) := reference .x86_64 write half (ptr s) q s.mem

def Agrees (s t : Cpu) (q : Request) :=
  t.mxcsr = nextFlags s q ∧ t.regs.rax = 0 ∧
  ∀ y, ¬scratch s y → Mem.read t.mem y = Mem.read (result s q) y

end Libp2p.ScoreDuplicate.X86_64
