import Models.OnOpenStreamX86_64Segments

namespace Libp2p.OnOpenStream.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def invoke (s : Cpu) (back key third : Word) (m : Mem) : Cpu :=
  {s with regs := {s.regs with rsp := link s, rsi := key, rdx := third}, mem := write m (link s) back}

local instance : Peer.X86_64.Placement := peerPlacement

def actionRights (r : Rights) : ShellEvent.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

def looked (b : Word) (s : Cpu) (q : Request) :=
  Peer.X86_64.returnMemory (b-100096) (invoke s (b+48) (arg s+16) (frame s+88) (saved s)) q.peers

def connected (b : Word) (s : Cpu) (q : Request) :=
  write (looked b s q) (frame s+64) (conn q)

def allocMem (b : Word) (s : Cpu) (q : Request) :=
  let m := write (connected b s q) (frame s+56) (4)
  let m := write m (frame s+80) (word q.count)
  let m := write m (frame s+96) (word (bytes q))
  m

def allocate (b : Word) (s : Cpu) (q : Request) :=
  HeapAlloc.expected write (ptr s) (frame s+72) q.heap (write (allocMem b s q) (link s) (b+177))

def copyMem (b : Word) (s : Cpu) (q : Request) :=
  let m := write (allocate b s q) (frame s+104) (word (bytes q))
  let m := write m (frame s+128) (word (bytes q))
  let m := write m (frame s+88) (0)
  let m := write m (frame s+112) (0)
  let m := write m (frame s+120) (0)
  m

def Copied (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  Copy.X86_64.Shadow m (Copy.runJob (Copy.X86_64.byteView (write (copyMem b s q) (link s) (b+258)))
    (copyJob q) (arg s+40).toNat (ptr s+allocation q).toNat).2

def pack (s : Cpu) (q : StreamOpen.Request) (m : Mem) :=
  let m := write (m) (frame s+88) (StreamOpen.conn q)
  let m := write m (frame s+96) (q.target)
  let m := write m (frame s+104) (q.tag)
  let m := write m (frame s+112) (q.list)
  let m := write m (frame s+120) (q.count)
  m

def attempt (b : Word) (s : Cpu) (m : Mem) (stream : StreamOpen.Request) :=
  StreamOpen.X86_64.result (b+9776) (invoke s (b+337) (frame s+88) (frame s+128) (pack s stream m)) stream

def notice (s : Cpu) (m : Mem) :=
  let m := write (m) (frame s+88) (32)
  let m := write m (frame s+96) (12)
  m

def reserved (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  ActionReserve.appendRecord write (out s) (action q) (write (notice s m) (link s) (b+389))

def report (b : Word) (s : Cpu) (q : Request) (m : Mem) (why : Word) :=
  failure write (out s) q why (write (notice s m) (link s) (b+389))

def result (b : Word) (s : Cpu) (q : Request) (copied : Mem) :=
  reference (fun m heap => HeapAlloc.expected write (ptr s) (frame s+72) heap
      (write (write (write (write m (frame s+56) 4) (frame s+80) (word q.count)) (frame s+96) (word (bytes q))) (link s) (b+177)))
    (fun _ _ => copied) (attempt b s) (report b s q) q
    (if peer q = 0 then looked b s q else connected b s q)

def Matches (b : Word) (s t : Cpu) (q : Request) :=
  ∃ m, (selected q → Copied b s q m) ∧ t.mem = result b s q m

def Pending (b : Word) (s : Cpu) (q : Request) (m : Mem) : Prop :=
  if peer q = 0 then m = looked b s q
  else if phase q ≠ 6 then m = connected b s q
  else if allocation q = 0 then m = allocate b s q
  else ∃ a, Copied b s q a ∧ m = attempt b s a q.stream

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

def lookupArgs (b : Word) (s u : Cpu) :=
  AtCall s u (b-100096) (b+48) (ptr s) (arg s+16) (write (saved s) (link s) (b+48)) ∧
    out u = (frame s+88)

def allocateArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b+624) (b+177) (ptr s) (frame s+96) (write (allocMem b s q) (link s) (b+177)) ∧
    out u = (frame s+72)

def copyArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-102176) (b+258) (frame s+88) (arg s+40) (write (copyMem b s q) (link s) (b+258)) ∧
    out u = (ptr s+allocation q)

def attemptArgs (b : Word) (s u : Cpu) (q : Request) (m : Mem) :=
  AtCall s u (b+9776) (b+337) (ptr s) (frame s+88) (write (pack s q.stream m) (link s) (b+337)) ∧
    out u = (frame s+128)

def notifyArgs (b : Word) (s u : Cpu) (m : Mem) :=
  AtCall s u (b-100512) (b+389) (out s) (frame s+88) (write (notice s m) (link s) (b+389))

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 102176 ≤ b.toNat ∧ b.toNat + 10361 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 1440 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) (out s) q
  cLookup : canonical (b-100096) = true
  cAllocate : canonical (b+624) = true
  cCopy : canonical (b-102176) = true
  cAttempt : canonical (b+9776) = true
  cNotify : canonical (b-100512) = true
  branches : ∀ off ∈ offsets, canonical (b+word off) = true
  stack : ∀ i, i+8 ≤ 152 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  inputSpan : (arg s).toNat + (40+bytes q) ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) (40+bytes q) a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  privateStack : ∀ a, nested s a →
    ¬scratch s a ∧ ¬Region (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 40+bytes q → r.read (arg s+word i) 8
  actionSpan : (out s).toNat + q.capacity ≤ 2^64
  actionAlign : (out s).toNat % 8 = 0
  actionSeparate : ∀ x, Region (out s) q.capacity x →
    ¬scratch s x ∧ ¬Region (ptr s) q.extent x ∧ ¬nested s x
  actionAccess : ∀ i, i+8 ≤ q.capacity → r.read (out s+word i) 8 ∧ r.write (out s+word i) 8
  checked : Checked (read s.mem) s.mem.read (arg s) q
  attemptSpace : ∀ u m, Copied b s q m → attemptArgs b s u q m →
    ∀ x, StreamOpen.X86_64.owned u q.stream x → edits s q x ∨ Region (frame s+128) 8 x
  lookupEntry : ∀ u, lookupArgs b s u → Peer.X86_64.Entry (b-100096) u q.extent q.peers
  allocateEntry : online q → ∀ u, allocateArgs b s u q → HeapAlloc.X86_64.Boundary r (b+624) u q.heap
  copyEntry : selected q → ∀ u, copyArgs b s u q → Copy.X86_64.Entry (b-102176) u (bytes q) (bytes q)
  attemptEntry : selected q → ∀ u m, Copied b s q m → attemptArgs b s u q m → StreamOpen.X86_64.Boundary r (b+9776) u q.stream
  notifyEntry : failed q → ∀ u m, Pending b s q m →
    notifyArgs b s u m → ShellEvent.X86_64.Boundary (actionRights r) (b-100512) u (action q)

inductive Block where
  | code (path : List (Fin 93))
  | lookup | allocate | copy | attempt | notify

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .lookup => lookupArgs b s u ∧ Peer.X86_64.Entry (b-100096) u q.extent q.peers ∧
      Peer.X86_64.Run (b-100096) u q.peers v
  | .allocate => allocateArgs b s u q ∧ HeapAlloc.X86_64.Boundary r (b+624) u q.heap ∧
      HeapAlloc.X86_64.Run r (b+624) u v q.heap
  | .copy => selected q ∧ copyArgs b s u q ∧ Copy.X86_64.Entry (b-102176) u (bytes q) (bytes q) ∧
      Copy.X86_64.Serial (b-102176) u v
  | .attempt => ∃ m, attemptArgs b s u q m ∧ StreamOpen.X86_64.Boundary r (b+9776) u q.stream ∧
      StreamOpen.X86_64.Run r (b+9776) u v q.stream
  | .notify => ∃ m, notifyArgs b s u m ∧ ShellEvent.X86_64.Boundary (actionRights r) (b-100512) u (action q) ∧
      ActionReserve.X86_64.Run (actionRights r) (b-100512) u v (action q)

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks


def failureRoute (q : Request) : List Block :=
  [.code requestPath,.notify,.code checkRoomPath] ++
  (if ShellEvent.Fits (action q) then [.code reportPath] else []) ++ [.code finishPath]

def streamRoute (q : Request) : List Block :=
  [.code prepareCopyPath,.copy,.code submitPath,.attempt,.code inspectOpenPath] ++
  (if opened q = 0 then failureRoute q else [.code finishPath])

def heapRoute (q : Request) : List Block :=
  [.code preparePath,.allocate,.code reservePath] ++
  (if allocation q = 0 then failureRoute q else streamRoute q)

def route (q : Request) : List Block :=
  [.code savePath,.lookup,.code checkPath] ++
  (if peer q = 0 then failureRoute q else
    .code inspectPath :: (if phase q ≠ 6 then failureRoute q else heapRoute q))

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

end Libp2p.OnOpenStream.X86_64
