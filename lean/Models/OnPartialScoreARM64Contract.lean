import Models.OnPartialScoreARM64Segments

namespace Libp2p.OnPartialScore.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def indexed (s : State) (q : Request) := Memory.write64 (saved s) (frame s+40) (peer q)
def searching (s : State) (q : Request) := indexed s q
def located (s : State) (q : Request) := Memory.write64 (searching s q) (frame s+48) (topic q)
def prepared (s : State) (q : Request) := Memory.write64 (located s q) (frame s+56) 1
def accepted (s : State) (q : Request) := prepared s q
def rejected (s : State) (q : Request) := prepared s q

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
  extent : 41072 ≤ b.toNat ∧ b.toNat + 2304 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 160 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 80 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 40, s.readReg64 .lr ≠ b+word (4 * i.val)
  eventSpan : (arg s).toNat + 288 ≤ 2^64
  stateSpan : (ptr s).toNat + q.key.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 160 a ∧ ¬Contains (arg s) 288 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.key.extent a
  stateRights : ∀ i, i+8 ≤ q.key.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  handleR : s.mem.canRead (arg s+272) 8 = true
  decisionR : s.mem.canRead (arg s+280) 8 = true
  startFieldR : s.mem.canRead (ptr s+1328) 8 = true
  countR : s.mem.canRead (ptr s+1336) 8 = true
  peerRowR : index q < q.peers.count → s.mem.canRead (peerAddr (ptr s) q) 8 = true
  findEntry : connected q → ∀ u,
    AtCall s u (b-41072) (b+88) (ptr s) (arg s) (searching s q) →
    out u = frame s+48 → TopicFind.ARM64.CallBoundary (b-41072) u q.key
  acceptEntry : connected q → found q → accept q → ScoreDelivery.Valid (delivery q) → ∀ u,
    AtCall s u (b-12608) (b+140) (ptr s) (frame s+40) (accepted s q) →
    ScoreDelivery.ARM64.CallBoundary (b-12608) u (delivery q)
  rejectEntry : connected q → found q → ¬accept q → ScoreInvalid.Valid (reject q) → ∀ u,
    AtCall s u (b+1952) (b+148) (ptr s) (frame s+40) (rejected s q) →
    ScoreInvalid.ARM64.CallBoundary (b+1952) u (reject q)

inductive Block where
  | code (path : List (Fin 40))
  | find
  | deliver
  | invalid

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .find => ptr u = ptr s ∧ arg u = arg s ∧ out u = frame s+48 ∧ u.sp = frame s ∧
      TopicFind.ARM64.CallBoundary (b-41072) u q.key ∧ TopicFind.ARM64.Run (b-41072) u v q.key
  | .deliver => connected q ∧ found q ∧ accept q ∧ ptr u = ptr s ∧ arg u = frame s+40 ∧ u.sp = frame s ∧
      ScoreDelivery.ARM64.CallBoundary (b-12608) u (delivery q) ∧ ScoreDelivery.ARM64.Execution (b-12608) u v (delivery q)
  | .invalid => connected q ∧ found q ∧ ¬accept q ∧ ptr u = ptr s ∧ arg u = frame s+40 ∧ u.sp = frame s ∧
      ScoreInvalid.ARM64.CallBoundary (b+1952) u (reject q) ∧ ScoreInvalid.ARM64.Execution (b+1952) u v (reject q)

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks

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

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

def nextFlags (s : State) (q : Request) :=
  if connected q ∧ found q then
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

def result (s : State) (q : Request) := reference .arm64 Memory.write64 (ptr s) q s.mem

def Agrees (s t : State) (q : Request) :=
  t.fpsr = nextFlags s q ∧ ptr t = 0 ∧
  ∀ y, ¬scratch s y → Memory.read8 t.mem y = Memory.read8 (result s q) y

end Libp2p.OnPartialScore.ARM64
