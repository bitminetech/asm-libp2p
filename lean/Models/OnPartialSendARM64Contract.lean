import Models.OnPartialSendARM64Segments

namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def staged (s : State) := Memory.write64 (saved s) (frame s+32) (out s)
def indexed (s : State) (q : Request) := Memory.write64 (staged s) (frame s+40) (peer q)
def cached (s : State) (q : Request) := Memory.write64 (indexed s q) (frame s+56) (slotOffset q)
def searching (s : State) (q : Request) := cached s q
def located (s : State) (q : Request) := Memory.write64 (searching s q) (frame s+48) (topic q)
def ready (s : State) (q : Request) := if msg q = 0 then cached s q else located s q
def submitted (s : State) (q : Request) := Memory.write64 (ready s q) (descriptor (arg s) q+40) (slotOffset q)
def passed (s : State) (q : Request) := submitted s q
def nested (s : State) (x : Word) :=
  Contains (frame s-48) 48 x ∨ Contains (frame s-48-32) 32 x
def buffers (s : State) (x : Word) := Contains (arg s+296) 304 x
def allBytes (s : State) (q : Request) (x : Word) := owned s q x ∨ buffers s x ∨ nested s x

def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a, ¬allBytes s q a → t.mem.cells a = s.mem.cells a)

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
  extent : 22512 ≤ b.toNat ∧ b.toNat + 31280 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 160 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 80 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 61, s.readReg64 .lr ≠ b+word (4 * i.val)
  eventSpan : (arg s).toNat + 600 ≤ 2^64
  stateSpan : (ptr s).toNat + q.key.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 244 a ∧ ¬Contains (arg s) 600 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.key.extent a
  stateRights : ∀ i, i+8 ≤ q.key.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  handleR : s.mem.canRead (arg s+272) 8 = true
  decisionR : s.mem.canRead (arg s+280) 8 = true
  startFieldR : s.mem.canRead (ptr s+1328) 8 = true
  countR : s.mem.canRead (ptr s+1336) 8 = true
  peerRowR : index q < q.peers.count → s.mem.canRead (peerAddr (ptr s) q) 8 = true
  payloadSpan : (out s).toNat + q.extent ≤ 2^64
  payloadAlign : (out s).toNat % 8 = 0
  protectedCode : ∀ x, allBytes s q x → ¬Contains b 244 x ∧ ¬Contains (s.readReg64 .lr) 4 x ∧ ¬Contains (out s) q.extent x
  outer : ∀ x, localBytes s x → ¬nested s x ∧ ¬buffers s x
  separateState : ∀ x, nested s x → ¬Contains (ptr s) q.key.extent x ∧ ¬Contains (arg s) 600 x
  enableR : s.mem.canRead (ptr s+1216) 8 = true
  metaR : s.mem.canRead (arg s+288) 8 = true
  topicsR : s.mem.canRead (ptr s+1352) 8 = true
  matrixR : s.mem.canRead (ptr s+1360) 8 = true
  capsR : index q < q.peers.count → s.mem.canRead (peerAddr (ptr s) q+72) 8 = true
  subR : connected q → found q → s.mem.canRead (topicAddr (ptr s) q) 8 = true
  destR : s.mem.canWrite (descriptor (arg s) q+40) 8 = true
  findEntry : approved q → msg q ≠ 0 → ∀ u,
    AtCall s u (b-22512) (b+124) (ptr s) (arg s) (searching s q) →
    out u = frame s+48 → TopicFind.ARM64.CallBoundary (b-22512) u q.key
  sendEntry : ∀ full, selection q = some full → ∀ u,
    AtCall s u (b+27184) (b+232) (ptr s) (arg s+offset full) (passed s q) →
    out u = out s → GSSendPartial.ARM64.CallBoundary (b+27184) u (packet q full)

inductive Block where
  | code (path : List (Fin 61))
  | find
  | transmit (full : Bool)

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .find => ptr u = ptr s ∧ arg u = arg s ∧ out u = frame s+48 ∧ u.sp = frame s ∧
      TopicFind.ARM64.CallBoundary (b-22512) u q.key ∧ TopicFind.ARM64.Run (b-22512) u v q.key
  | .transmit full => selection q = some full ∧ AtCall s u (b+27184) (b+232) (ptr s) (arg s+offset full) (passed s q) ∧
      out u = out s ∧ GSSendPartial.ARM64.CallBoundary (b+27184) u (packet q full) ∧ GSSendPartial.ARM64.Run (b+27184) u v (packet q full)

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks

def finish : List Block := [.code exitPath]
def launch (full : Bool) : List Block := .code sendPath :: .transmit full :: finish
def fallback (q : Request) : List Block := .code metadataPath ::
  if metaLen q = 0 then finish else .code shortPath :: launch false
def subscribedPath (q : Request) : List Block := .code subscriptionPath ::
  if wants q then .code fullPath :: launch true else fallback q
def searched (q : Request) : List Block := .code findPath :: .find :: .code inspectPath ::
  if found q then subscribedPath q else fallback q
def eligible (q : Request) : List Block := .code cachePath ::
  if msg q = 0 then fallback q else searched q
def negotiatedPath (q : Request) : List Block := .code flagsPath ::
  if negotiated q then eligible q else finish
def checked (q : Request) : List Block := .code checkPath ::
  if connected q then negotiatedPath q else finish
def validate (q : Request) : List Block := .code lookupPath ::
  if index q < q.peers.count then checked q else finish
def route (q : Request) : List Block := .code startPath ::
  if q.enabled = 0 then finish else validate q

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

def Matches (b : Word) (s : State) (q : Request) (t : State) :=
  reference (∀ x, ¬scratch s x → t.mem.cells x = s.mem.cells x)
    (fun full req => ∃ u, AtCall s u (b+27184) (b+232) (ptr s) (arg s+offset full) (passed s q) ∧
      out u = out s ∧ t.mem = GSSendPartial.ARM64.result (b+27184) u req ∧ GSSendPartial.Outcome req) q

end Libp2p.OnPartialSend.ARM64
