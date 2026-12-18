import Models.OnPartialSendX86_64Segments

namespace Libp2p.OnPartialSend.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def staged (s : Cpu) := write (saved s) (frame s+16) (out s)
def indexed (s : Cpu) (q : Request) := write (staged s) (frame s+24) (peer q)
def cached (s : Cpu) (q : Request) := write (indexed s q) (frame s+40) (slotOffset q)
def searching (b : Word) (s : Cpu) (q : Request) := write (cached s q) (link s) (b+151)
def located (b : Word) (s : Cpu) (q : Request) := write (searching b s q) (frame s+32) (topic q)
def ready (b : Word) (s : Cpu) (q : Request) := if msg q = 0 then cached s q else located b s q
def submitted (b : Word) (s : Cpu) (q : Request) := write (ready b s q) (descriptor (arg s) q+40) (slotOffset q)
def passed (b : Word) (s : Cpu) (q : Request) := write (submitted b s q) (link s) (b+264)
def nested (s : Cpu) (x : Word) :=
  Region (link s-32) 32 x ∨ Region (link s-32-32) 32 x
def buffers (s : Cpu) (x : Word) := Region (arg s+296) 304 x
def allBytes (s : Cpu) (q : Request) (x : Word) := owned s q x ∨ buffers s x ∨ nested s x

def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬allBytes s q a → t.mem.read a = s.mem.read a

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
  extent : 23872 ≤ b.toNat ∧ b.toNat + 33616 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 160 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  cQuit : canonical (b+264) = true
  cMeta : canonical (b+219) = true
  cSend : canonical (b+241) = true
  cFind : canonical (b-23872) = true
  cOk : canonical (b+29520) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + 600 ≤ 2^64
  stateSpan : (ptr s).toNat + q.key.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 600 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.key.extent a
  stateRights : ∀ i, i+8 ≤ q.key.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  handleR : r.read (arg s+272) 8
  decisionR : r.read (arg s+280) 8
  startFieldR : r.read (ptr s+1328) 8
  countR : r.read (ptr s+1336) 8
  peerRowR : index q < q.peers.count → r.read (peerAddr (ptr s) q) 8
  payloadSpan : (out s).toNat + q.extent ≤ 2^64
  payloadAlign : (out s).toNat % 8 = 0
  protectedCode : ∀ x, allBytes s q x → ¬Region b image.length x ∧ ¬Region (s.regs.rsp) 8 x ∧ ¬Region (out s) q.extent x
  outer : ∀ x, localBytes s x → ¬nested s x ∧ ¬buffers s x
  separateState : ∀ x, nested s x → ¬Region (ptr s) q.key.extent x ∧ ¬Region (arg s) 600 x
  enableR : r.read (ptr s+1216) 8
  metaR : r.read (arg s+288) 8
  topicsR : r.read (ptr s+1352) 8
  matrixR : r.read (ptr s+1360) 8
  capsR : index q < q.peers.count → r.read (peerAddr (ptr s) q+72) 8
  subR : connected q → found q → r.read (topicAddr (ptr s) q) 8
  destR : r.write (descriptor (arg s) q+40) 8
  findEntry : approved q → msg q ≠ 0 → ∀ u,
    AtCall s u (b-23872) (b+151) (ptr s) (arg s) (searching b s q) →
    out u = frame s+32 → TopicFind.X86_64.Boundary (findRights r) (b-23872) u q.key
  sendEntry : ∀ full, selection q = some full → ∀ u,
    AtCall s u (b+29520) (b+264) (ptr s) (arg s+offset full) (passed b s q) →
    out u = out s → GSSendPartial.X86_64.Boundary r (b+29520) u (packet q full)

inductive Block where
  | code (path : List (Fin 57))
  | find
  | transmit (full : Bool)

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .find => ptr u = ptr s ∧ arg u = arg s ∧ out u = frame s+32 ∧ u.regs.rsp = link s ∧
      TopicFind.X86_64.Boundary (findRights r) (b-23872) u q.key ∧ TopicFind.X86_64.Run (findRights r) (b-23872) u v q.key
  | .transmit full => selection q = some full ∧ AtCall s u (b+29520) (b+264) (ptr s) (arg s+offset full) (passed b s q) ∧
      out u = out s ∧ GSSendPartial.X86_64.Boundary r (b+29520) u (packet q full) ∧ GSSendPartial.X86_64.Run r (b+29520) u v (packet q full)

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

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

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

def Matches (b : Word) (s : Cpu) (q : Request) (t : Cpu) :=
  reference (∀ x, ¬scratch s x → t.mem.read x = s.mem.read x)
    (fun full req => ∃ u, AtCall s u (b+29520) (b+264) (ptr s) (arg s+offset full) (passed b s q) ∧
      out u = out s ∧ t.mem = GSSendPartial.X86_64.result (b+29520) u req ∧ GSSendPartial.Outcome req) q

end Libp2p.OnPartialSend.X86_64
