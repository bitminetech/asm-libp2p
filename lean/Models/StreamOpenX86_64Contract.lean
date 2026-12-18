import Models.StreamOpenX86_64Segments

namespace Libp2p.StreamOpen.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def queueRights (r : Rights) : TopicGet.Scan.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

def invoke (s : Cpu) (back key third : Word) (m : Mem) : Cpu :=
  {s with regs := {s.regs with rsp := link s, rsi := key, rdx := third}, mem := write m (link s) back}

def initial (s : Cpu) (q : Request) :=
  write (saved s) (frame s+64) (conn q)

def allocation (s : Cpu) (q : Request) (m : Mem) :=
  write (write m (frame s+72) (wire q)) (frame s+80) 1

def allocMem (_b : Word) (s : Cpu) (q : Request) :=
  allocation s q (reserve write (ptr s) q (initial s q))

def allocated (b : Word) (s : Cpu) (q : Request) :=
  StreamNew.X86_64.result (b-77872) (invoke s (b+125) (frame s+64) (frame s+88) (allocMem b s q)) (create q)

def selected (b : Word) (s : Cpu) (q : Request) :=
  write (allocated b s q) (frame s+64) (slot q)

def greeting (s : Cpu) (m : Mem) := write m (frame s+72) 19

def greetMem (b : Word) (s : Cpu) (q : Request) :=
  greeting s (configure write (ptr s) q (selected b s q))

def offerMem (b : Word) (s : Cpu) (q : Request) :=
  StreamMsOut.X86_64.result (b-76256) (invoke s (b+238) (frame s+64) (b-86456) (greetMem b s q)) (hello q)

def offered (b : Word) (s : Cpu) (q : Request) :=
  StreamPropose.X86_64.result (b-75728) (invoke s (b+258) (frame s+64) 0 (offerMem b s q)) q.offer

def abandoned (b : Word) (s : Cpu) (q : Request) :=
  if StreamMsOut.status (hello q) ≠ 0 then offerMem b s q else offered b s q

def dropMem (b : Word) (s : Cpu) (q : Request) := allocated b s q

def pack (s : Cpu) (q : Request) (m : Mem) :=
  let p := ptr s
  let row := p + slot q
  let owner := p + conn q
  let next := read m (row+112)
  let successor := if next = -1 then 0 else read m (p+1312) + next * 368 + 120
  let u := write m (frame s+96) (conn q)
  let u := write u (frame s+72) (0)
  let u := write u (frame s+120) (0)
  let u := write u (frame s+80) (read m (row+288))
  let u := write u (frame s+104) (conn q+1520)
  let u := write u (frame s+88) (read m (owner+1520))
  let u := write u (frame s+176) (read m (owner+1528))
  let u := write u (frame s+184) (read m (owner+1544))
  let u := write u (frame s+192) (read m (owner+1464))
  let u := write u (frame s+128) (read m (row+24))
  let u := write u (frame s+136) (read m (row+96))
  let u := write u (frame s+144) (read m (row+104))
  let u := write u (frame s+152) ((read m row <<< 32) >>> 32)
  let u := write u (frame s+160) (next)
  let u := write u (frame s+168) (-1)
  let u := write u (frame s+112) (successor)
  u

def disposeMem (b : Word) (s : Cpu) (q : Request) := pack s q (abandoned b s q)

def result (b : Word) (s : Cpu) (q : Request) :=
  reference write
    (fun m =>
      let u := StreamNew.X86_64.result (b-77872) (invoke s (b+125) (frame s+64) (frame s+88) (allocation s q m)) (create q)
      if slot q = 0 then u else write u (frame s+64) (slot q))
    (fun m => StreamMsOut.X86_64.result (b-76256) (invoke s (b+238) (frame s+64) (b-86456) (greeting s m)) (hello q))
    (fun m => StreamPropose.X86_64.result (b-75728) (invoke s (b+258) (frame s+64) 0 (m)) q.offer)
    (fun m => StreamFree.X86_64.result (b-928) (invoke s (b+534) (frame s+64) 0 (pack s q m)) q.cleanup)
    (fun m => HeapFree.X86_64.result (invoke s (b+555) (arg s+24) 0 (m)) q.unused)
    (ptr s) (out s) q (initial s q)

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

def allocArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-77872) (b+125) (ptr s) (frame s+64) (write (allocMem b s q) (link s) (b+125)) ∧
    out u = (frame s+88)

def greetArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-76256) (b+238) (ptr s) (frame s+64) (write (greetMem b s q) (link s) (b+238)) ∧
    out u = (b-86456)

def offerArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-75728) (b+258) (ptr s) (frame s+64) (write (offerMem b s q) (link s) (b+258))

def disposeArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-928) (b+534) (ptr s) (frame s+64) (write (disposeMem b s q) (link s) (b+534))

def dropArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-111232) (b+555) (ptr s) (arg s+24) (write (dropMem b s q) (link s) (b+555))

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 111232 ≤ b.toNat ∧ b.toNat + 585 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 1264 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  cAlloc : canonical (b-77872) = true
  cGreet : canonical (b-76256) = true
  cOffer : canonical (b-75728) = true
  cDispose : canonical (b-928) = true
  cDrop : canonical (b-111232) = true
  branches : ∀ off ∈ offsets, canonical (b+word off) = true
  stack : ∀ i, i+8 ≤ 232 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  inputSpan : (arg s).toNat + 40 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 40 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  privateStack : ∀ a, nested s a →
    ¬scratch s a ∧ ¬Region (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 40 → r.read (arg s+word i) 8
  outputW : r.write (out s) 8
  outputSpan : (out s).toNat + 8 ≤ 2^64
  outputAlignment : (out s).toNat % 8 = 0
  outputSeparate : ∀ x, Region (out s) 8 x → ¬Region (ptr s) q.extent x ∧ ¬scratch s x ∧ ¬nested s x
  literal : ∀ x, owned s q x → ¬Region (b-86456) 19 x
  allocSpace : ∀ u, allocArgs b s u q → ∀ x, StreamNew.X86_64.owned u (create q) x →
    edits s q x ∨ Region (frame s+88) 8 x
  allocEntry : ∀ u, allocArgs b s u q → StreamNew.X86_64.Boundary r (b-77872) u (create q)
  greetSpace : slot q ≠ 0 → ∀ u, greetArgs b s u q → ∀ x, StreamMsOut.X86_64.owned u (hello q) x →
    edits s q x
  greetEntry : slot q ≠ 0 → ∀ u, greetArgs b s u q → StreamMsOut.X86_64.Boundary (queueRights r) (b-76256) u (hello q)
  offerSpace : ready q → ∀ u, offerArgs b s u q → ∀ x, StreamPropose.X86_64.owned u q.offer x →
    edits s q x
  offerEntry : ready q → ∀ u, offerArgs b s u q → StreamPropose.X86_64.Boundary (queueRights r) (b-75728) u q.offer
  disposeSpace : release q → ∀ u, disposeArgs b s u q → ∀ x, StreamFree.X86_64.owned u q.cleanup x →
    edits s q x
  disposeEntry : release q → ∀ u, disposeArgs b s u q → StreamFree.X86_64.Boundary r (b-928) u q.cleanup
  dropSpace : slot q = 0 → ∀ u, dropArgs b s u q → ∀ x, HeapFree.X86_64.owned u q.unused x →
    edits s q x
  dropEntry : slot q = 0 → ∀ u, dropArgs b s u q → HeapFree.X86_64.Boundary r (b-111232) u q.unused

inductive Block where
  | code (path : List (Fin 113))
  | alloc | greet | offer | dispose | drop

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .alloc => allocArgs b s u q ∧ StreamNew.X86_64.Boundary r (b-77872) u (create q) ∧
      StreamNew.X86_64.Run r (b-77872) u v (create q)
  | .greet => greetArgs b s u q ∧ StreamMsOut.X86_64.Boundary (queueRights r) (b-76256) u (hello q) ∧
      StreamMsOut.X86_64.Run (queueRights r) (b-76256) u v (hello q)
  | .offer => offerArgs b s u q ∧ StreamPropose.X86_64.Boundary (queueRights r) (b-75728) u q.offer ∧
      StreamPropose.X86_64.Run (queueRights r) (b-75728) u v q.offer
  | .dispose => disposeArgs b s u q ∧ StreamFree.X86_64.Boundary r (b-928) u q.cleanup ∧
      StreamFree.X86_64.Run r (b-928) u v q.cleanup
  | .drop => dropArgs b s u q ∧ HeapFree.X86_64.Boundary r (b-111232) u q.unused ∧
      HeapFree.X86_64.Run r (b-111232) u v q.unused

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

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

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

end Libp2p.StreamOpen.X86_64
