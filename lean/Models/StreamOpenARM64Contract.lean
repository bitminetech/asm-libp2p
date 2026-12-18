import Models.StreamOpenARM64Segments

namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def invoke (s : State) (back key third : Word) (m : Memory) : State :=
  let t := ({s with mem := m, sp := frame s} : State)
  let t := (t.writeReg64 .x29 (frame s)).writeReg64 .lr back
  (t.writeReg64 .x1 key).writeReg64 .x2 third

def initial (s : State) (q : Request) :=
  Memory.write64 (saved s) (frame s+48) (conn q)

def allocation (s : State) (q : Request) (m : Memory) :=
  Memory.write64 (Memory.write64 m (frame s+56) (wire q)) (frame s+64) 1

def allocMem (_b : Word) (s : State) (q : Request) :=
  allocation s q (reserve Memory.write64 (ptr s) q (initial s q))

def allocated (b : Word) (s : State) (q : Request) :=
  StreamNew.ARM64.result (invoke s (b+100) (frame s+48) (frame s+72) (allocMem b s q)) (create q)

def selected (b : Word) (s : State) (q : Request) :=
  Memory.write64 (allocated b s q) (frame s+48) (slot q)

def greeting (s : State) (m : Memory) := Memory.write64 m (frame s+56) 19

def greetMem (b : Word) (s : State) (q : Request) :=
  greeting s (configure Memory.write64 (ptr s) q (selected b s q))

def offerMem (b : Word) (s : State) (q : Request) :=
  StreamMsOut.ARM64.result (b-70608) (invoke s (b+184) (frame s+48) (b-80792) (greetMem b s q)) (hello q)

def offered (b : Word) (s : State) (q : Request) :=
  StreamPropose.ARM64.result (b-71056) (invoke s (b+200) (frame s+48) 0 (offerMem b s q)) q.offer

def abandoned (b : Word) (s : State) (q : Request) :=
  if StreamMsOut.status (hello q) ≠ 0 then offerMem b s q else offered b s q

def dropMem (b : Word) (s : State) (q : Request) := allocated b s q

def pack (s : State) (q : Request) (m : Memory) :=
  let p := ptr s
  let row := p + slot q
  let owner := p + conn q
  let next := Memory.read64 m (row+112)
  let successor := if next = -1 then 0 else Memory.read64 m (p+1312) + next * 368 + 120
  let u := Memory.write64 m (frame s+80) (conn q)
  let u := Memory.write64 u (frame s+56) (0)
  let u := Memory.write64 u (frame s+104) (0)
  let u := Memory.write64 u (frame s+64) (Memory.read64 m (row+288))
  let u := Memory.write64 u (frame s+88) (conn q+1520)
  let u := Memory.write64 u (frame s+72) (Memory.read64 m (owner+1520))
  let u := Memory.write64 u (frame s+160) (Memory.read64 m (owner+1528))
  let u := Memory.write64 u (frame s+168) (Memory.read64 m (owner+1544))
  let u := Memory.write64 u (frame s+176) (Memory.read64 m (owner+1464))
  let u := Memory.write64 u (frame s+112) (Memory.read64 m (row+24))
  let u := Memory.write64 u (frame s+120) (Memory.read64 m (row+96))
  let u := Memory.write64 u (frame s+128) (Memory.read64 m (row+104))
  let u := Memory.write64 u (frame s+136) ((Memory.read64 m row <<< 32) >>> 32)
  let u := Memory.write64 u (frame s+144) (next)
  let u := Memory.write64 u (frame s+152) (-1)
  let u := Memory.write64 u (frame s+96) (successor)
  u

def disposeMem (b : Word) (s : State) (q : Request) := pack s q (abandoned b s q)

def result (b : Word) (s : State) (q : Request) :=
  reference Memory.write64
    (fun m =>
      let u := StreamNew.ARM64.result (invoke s (b+100) (frame s+48) (frame s+72) (allocation s q m)) (create q)
      if slot q = 0 then u else Memory.write64 u (frame s+48) (slot q))
    (fun m => StreamMsOut.ARM64.result (b-70608) (invoke s (b+184) (frame s+48) (b-80792) (greeting s m)) (hello q))
    (fun m => StreamPropose.ARM64.result (b-71056) (invoke s (b+200) (frame s+48) 0 (m)) q.offer)
    (fun m => StreamFree.ARM64.result (b-912) (invoke s (b+400) (frame s+48) 0 (pack s q m)) q.cleanup)
    (fun m => HeapFree.ARM64.result (invoke s (b+420) (arg s+24) 0 (m)) q.unused)
    (ptr s) (out s) q (initial s q)

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  fp : t.readReg64 .x29 = frame s
  mem : t.mem = m

def allocArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-72256) (b+100) (ptr s) (frame s+48) (allocMem b s q) ∧
    out u = (frame s+72)

def greetArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-70608) (b+184) (ptr s) (frame s+48) (greetMem b s q) ∧
    out u = (b-80792)

def offerArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-71056) (b+200) (ptr s) (frame s+48) (offerMem b s q)

def disposeArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-912) (b+400) (ptr s) (frame s+48) (disposeMem b s q)

def dropArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-104592) (b+420) (ptr s) (arg s+24) (dropMem b s q)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 104592 ≤ b.toNat ∧ b.toNat + 444 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 1232 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 208 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 111, s.readReg64 .lr ≠ b+word (4 * i.val)
  inputSpan : (arg s).toNat + 40 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 444 a ∧ ¬Contains (arg s) 40 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  privateStack : ∀ a, nested s a →
    ¬scratch s a ∧ ¬Contains (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 40 → s.mem.canRead (arg s+word i) 8 = true
  outputW : s.mem.canWrite (out s) 8 = true
  outputSpan : (out s).toNat + 8 ≤ 2^64
  outputAlignment : (out s).toNat % 8 = 0
  outputSeparate : ∀ x, Contains (out s) 8 x → ¬Contains (ptr s) q.extent x ∧ ¬scratch s x ∧ ¬nested s x
  literal : ∀ x, owned s q x → ¬Contains (b-80792) 19 x
  allocSpace : ∀ u, allocArgs b s u q → ∀ x, StreamNew.ARM64.owned u (create q) x →
    edits s q x ∨ Contains (frame s+72) 8 x
  allocEntry : ∀ u, allocArgs b s u q → StreamNew.ARM64.CallBoundary (b-72256) u (create q)
  greetSpace : slot q ≠ 0 → ∀ u, greetArgs b s u q → ∀ x, StreamMsOut.ARM64.owned u (hello q) x →
    edits s q x
  greetEntry : slot q ≠ 0 → ∀ u, greetArgs b s u q → StreamMsOut.ARM64.CallBoundary (b-70608) u (hello q)
  offerSpace : ready q → ∀ u, offerArgs b s u q → ∀ x, StreamPropose.ARM64.owned u q.offer x →
    edits s q x
  offerEntry : ready q → ∀ u, offerArgs b s u q → StreamPropose.ARM64.CallBoundary (b-71056) u q.offer
  disposeSpace : release q → ∀ u, disposeArgs b s u q → ∀ x, StreamFree.ARM64.owned u q.cleanup x →
    edits s q x
  disposeEntry : release q → ∀ u, disposeArgs b s u q → StreamFree.ARM64.CallBoundary (b-912) u q.cleanup
  dropSpace : slot q = 0 → ∀ u, dropArgs b s u q → ∀ x, HeapFree.ARM64.owned u q.unused x →
    edits s q x
  dropEntry : slot q = 0 → ∀ u, dropArgs b s u q → HeapFree.ARM64.CallBoundary (b-104592) u q.unused

inductive Block where
  | code (path : List (Fin 111))
  | alloc | greet | offer | dispose | drop

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .alloc => allocArgs b s u q ∧ StreamNew.ARM64.CallBoundary (b-72256) u (create q) ∧
      StreamNew.ARM64.Run (b-72256) u v (create q)
  | .greet => greetArgs b s u q ∧ StreamMsOut.ARM64.CallBoundary (b-70608) u (hello q) ∧
      StreamMsOut.ARM64.Run (b-70608) u v (hello q)
  | .offer => offerArgs b s u q ∧ StreamPropose.ARM64.CallBoundary (b-71056) u q.offer ∧
      StreamPropose.ARM64.Run (b-71056) u v q.offer
  | .dispose => disposeArgs b s u q ∧ StreamFree.ARM64.CallBoundary (b-912) u q.cleanup ∧
      StreamFree.ARM64.Run (b-912) u v q.cleanup
  | .drop => dropArgs b s u q ∧ HeapFree.ARM64.CallBoundary (b-104592) u q.unused ∧
      HeapFree.ARM64.Run (b-104592) u v q.unused

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks

def failure : List Block := [.code clearPath, .code finishPath]
def cleanupRoute (q : Request) : List Block :=
  [.code cleanupPath, .code fieldsPath, .code linksPath] ++
  (if q.table.head = -1 then [] else [.code successorPath]) ++
  [.code retirePath, .dispose, .code returnedPath] ++ failure

def proposalRoute (q : Request) : List Block :=
  .code proposePath :: .offer :: .code checkProposalPath ::
    (if StreamPropose.status q.offer ≠ 0 then cleanupRoute q
      else [.code successPath,.code finishPath])

def selectedRoute (q : Request) : List Block :=
  .code configurePath :: .code sendPath :: .greet :: .code checkHeaderPath ::
    (if StreamMsOut.status (hello q) ≠ 0 then cleanupRoute q else proposalRoute q)

def route (q : Request) : List Block :=
  [.code savePath] ++
  (if quic q then [] else [.code muxPath] ++ (if yamux q then [.code yamuxPath] else []) ++ [.code bumpPath]) ++
  [.code allocatePath, .alloc, .code inspectPath] ++
  (if slot q = 0 then .code unusedPath :: .drop :: failure else selectedRoute q)

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

end Libp2p.StreamOpen.ARM64
