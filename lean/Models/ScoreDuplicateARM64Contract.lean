import Models.ScoreDuplicateARM64Segments

namespace Libp2p.ScoreDuplicate.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def indexed (s : State) (q : Request) := Memory.write64 (saved s) (frame s+40) (word q.peer)
def located (s : State) (q : Request) := Memory.write64 (indexed s q) (frame s+48) (word q.topic)
def prepared (s : State) (q : Request) (v : Word) := Memory.write64 (located s q) (frame s+56) v
def accepted (s : State) (q : Request) := prepared s q 0
def rejected (s : State) (q : Request) := prepared s q 1

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 224 ≤ b.toNat ∧ b.toNat + 16384 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 160 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 80 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 55, s.readReg64 .lr ≠ b+word (4 * i.val)
  eventSpan : (arg s).toNat + 40 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 220 a ∧ ¬Contains (arg s) 40 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  offsetR : s.mem.canRead (arg s+24) 8 = true
  peerR : s.mem.canRead (arg s) 8 = true
  presentR : s.mem.canRead (arg s+16) 8 = true
  countR : s.mem.canRead (arg s+8) 8 = true
  nowR : s.mem.canRead (arg s+32) 8 = true
  statusR : s.mem.canRead (seenAddr (ptr s) q+48) 8 = true
  validatedR : s.mem.canRead (seenAddr (ptr s) q+56) 8 = true
  packedR : s.mem.canRead (seenAddr (ptr s) q+64) 8 = true
  startFieldR : s.mem.canRead (ptr s+1344) 8 = true
  windowR : s.mem.canRead (topicAddr (ptr s) q+416) 8 = true
  headerW : s.mem.canWrite (seenAddr (ptr s) q+64) 8 = true
  slotW : q.entries.length < 12 → s.mem.canWrite (slot (ptr s) q) 2 = true
  acceptEntry : accept q → ScoreDelivery.Valid (delivery q) → ∀ u,
    AtCall s u (b-224) (b+128) (ptr s) (frame s+40) (accepted s q) →
    ScoreDelivery.ARM64.CallBoundary (b-224) u (delivery q)
  rejectEntry : penalize q → ScoreInvalid.Valid (reject q) → ∀ u,
    AtCall s u (b+14336) (b+156) (ptr s) (frame s+40) (rejected s q) →
    ScoreInvalid.ARM64.CallBoundary (b+14336) u (reject q)

inductive Block where
  | code (path : List (Fin 55))
  | deliver
  | invalid

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .deliver => accept q ∧ ptr u = ptr s ∧ arg u = frame s+40 ∧ u.sp = frame s ∧
      ScoreDelivery.ARM64.CallBoundary (b-224) u (delivery q) ∧ ScoreDelivery.ARM64.Execution (b-224) u v (delivery q)
  | .invalid => penalize q ∧ ptr u = ptr s ∧ arg u = frame s+40 ∧ u.sp = frame s ∧
      ScoreInvalid.ARM64.CallBoundary (b+14336) u (reject q) ∧ ScoreInvalid.ARM64.Execution (b+14336) u v (reject q)

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks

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

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

def nextFlags (s : State) (q : Request) :=
  if accept q ∨ penalize q then
    if accept q then ScoreDelivery.flags .arm64 ScoreDelivery.ARM64.raiseBits (delivery q) s.fpsr
    else if ScoreInvalid.active (reject q) then
      s.fpsr ||| BehaviourPenalty.ARM64.stickyBits (ScoreInvalid.increment .arm64 (reject q)).2
    else s.fpsr
  else s.fpsr

def Vectors (s t : State) :=
  ∀ j : BitVec 5, j ≠ 0 → j ≠ 1 → j ≠ 2 → t.readVReg128 j = s.readVReg128 j

def ABI (s t : State) :=
  t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ t.sp = s.sp ∧ Vectors s t ∧
    ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def half (m : Memory) (p : Word) (v : BitVec 16) := m.write16 p v

def result (s : State) (q : Request) := reference .arm64 Memory.write64 half (ptr s) q s.mem

def Agrees (s t : State) (q : Request) :=
  t.fpsr = nextFlags s q ∧ ptr t = 0 ∧
  ∀ y, ¬scratch s y → Memory.read8 t.mem y = Memory.read8 (result s q) y

end Libp2p.ScoreDuplicate.ARM64
