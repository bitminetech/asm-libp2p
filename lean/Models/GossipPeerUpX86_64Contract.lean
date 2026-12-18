import Models.GossipPeerUpX86_64Segments

namespace Libp2p.GossipPeerUp.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def invoke (s : Cpu) (back key third : Word) (m : Mem) : Cpu :=
  {s with regs := {s.regs with rsp := link s, rsi := key, rdx := third}, mem := write m (link s) back}

def lookupMem (s : Cpu) (q : Request) :=
  reset write (ptr s) q (saved s q)

def descriptor (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  let m := write (write (m) (link s) (b+80)) (frame s+64) (ring q)
  let m := write m (frame s+72) (word (bytes q))
  let m := write m (frame s+80) 0
  write m (frame s+88) (word (bytes q))

def wipeMem (b : Word) (s : Cpu) (q : Request) :=
  descriptor b s q (lookupMem s q)

def cleared (b : Word) (s : Cpu) (q : Request) :=
  Zero.X86_64.storeMany true (bytes q / 8) (write (wipeMem b s q) (link s) (b+143)) (ptr s+ring q)

def pack (s : Cpu) (q : StreamOpen.Request) (m : Mem) :=
  let m := write m (frame s+64) (StreamOpen.conn q)
  let m := write m (frame s+72) q.target
  let m := write m (frame s+80) q.tag
  let m := write m (frame s+88) q.list
  write m (frame s+96) q.count

def attemptMem (b : Word) (s : Cpu) (q : Request) := pack s q.stream (cleared b s q)

def resolveMem (b : Word) (s : Cpu) (q : Request) :=
  StreamOpen.X86_64.result (b+54800) (invoke s (b+262) (frame s+64) (frame s+104) (pack s q.stream (cleared b s q))) q.stream

def resolved (b : Word) (s : Cpu) (q : Request) := write (write (resolveMem b s q) (link s) (b+292)) (frame s+112) (indexOf q)

def result (b : Word) (s : Cpu) (q : Request) :=
  reference write
    (fun m dest n => Zero.X86_64.storeMany true (n / 8) (write (descriptor b s q m) (link s) (b+143)) dest)
    (fun m stream =>
      let u := StreamOpen.X86_64.result (b+54800) (invoke s (b+262) (frame s+64) (frame s+104) (pack s stream m)) stream
      if opened q = 0 then u else write (write (u) (link s) (b+292)) (frame s+112) (indexOf q))
    (ptr s) q (saved s q)

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

def lookupArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-3728) (b+80) (ptr s) (arg s) (write (lookupMem s q) (link s) (b+80)) ∧
    out u = (frame s+64)

def wipeArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-56992) (b+143) (frame s+72) (ptr s+ring q) (write (wipeMem b s q) (link s) (b+143))

def attemptArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b+54800) (b+262) (ptr s) (frame s+64) (write (attemptMem b s q) (link s) (b+262)) ∧
    out u = (frame s+104)

def resolveArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-23248) (b+292) (ptr s) (frame s+104) (write (resolveMem b s q) (link s) (b+292)) ∧
    out u = (frame s+112)

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 56992 ≤ b.toNat ∧ b.toNat + 55385 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 1424 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  cLookup : canonical (b-3728) = true
  cWipe : canonical (b-56992) = true
  cAttempt : canonical (b+54800) = true
  cResolve : canonical (b-23248) = true
  branches : ∀ off ∈ offsets, canonical (b+word off) = true
  stack : ∀ i, i+8 ≤ 136 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  inputSpan : (arg s).toNat + 8 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 8 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  privateStack : ∀ a, nested s a →
    ¬scratch s a ∧ ¬Region (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 8 → r.read (arg s+word i) 8
  ringInside : ∀ x, Region (ptr s+ring q) (bytes q) x → Region (ptr s) q.extent x
  peerInside : ∀ x, Region (ptr s+peer q) 184 x → Region (ptr s) q.extent x
  resetFields : read (write (lookupMem s q) (link s) (b+80)) (ptr s+1176) = word q.width
  clearedFields : Inputs (read (cleared b s q)) (ptr s) (arg s) q
  streamTable : opened q ≠ 0 → read (write (resolveMem b s q) (link s) (b+292)) (ptr s+1312) =
    word q.stream.table.streams.offset
  attemptSpace : ∀ u, attemptArgs b s u q → ∀ x, StreamOpen.X86_64.owned u q.stream x →
    edits s q x ∨ Region (frame s+104) 8 x
  lookupEntry : ∀ u, lookupArgs b s u q → DwRing.X86_64.Entry (b-3728) u
  wipeEntry : ∀ u, wipeArgs b s u q → Zero.X86_64.Entry (b-56992) u (bytes q)
  attemptEntry : ∀ u, attemptArgs b s u q → StreamOpen.X86_64.Boundary r (b+54800) u q.stream
  resolveEntry : opened q ≠ 0 → ∀ u, resolveArgs b s u q → StreamIndex.X86_64.Entry (b-23248) u

inductive Block where
  | code (path : List (Fin 65))
  | lookup | wipe | attempt | resolve

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .lookup => lookupArgs b s u q ∧ DwRing.X86_64.Entry (b-3728) u ∧
      DwRing.X86_64.Run (b-3728) u v ∧
      DwRing.X86_64.Runs (b-3728) DwRing.X86_64.path.length u v
  | .wipe => wipeArgs b s u q ∧ Zero.X86_64.Entry (b-56992) u (bytes q) ∧
      Zero.X86_64.Serial (b-56992) u v
  | .attempt => attemptArgs b s u q ∧ StreamOpen.X86_64.Boundary r (b+54800) u q.stream ∧
      StreamOpen.X86_64.Run r (b+54800) u v q.stream
  | .resolve => resolveArgs b s u q ∧ StreamIndex.X86_64.Entry (b-23248) u ∧
      StreamIndex.X86_64.Run (b-23248) u v ∧
      StreamIndex.X86_64.Runs (b-23248) StreamIndex.X86_64.path.length u v

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

def route (q : Request) : List Block :=
  [.code savePath,.lookup,.code preparePath,.wipe,.code planPath,.code submitPath,.attempt,
    .code inspectPath] ++ (if opened q = 0 then [] else [.code resolvePath,.resolve,.code publishPath]) ++
    [.code finishPath]

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

end Libp2p.GossipPeerUp.X86_64
