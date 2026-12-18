import Models.GSIDontWantX86_64Segments

namespace Libp2p.GSIDontWant.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def spilled (s : Cpu) (a : Word) (n : Nat) (d : Word) (m : Mem) :=
  let m := write m (frame s+16) (word n)
  let m := write m (frame s+24) a
  write m (frame s+32) d

def prepared (s : Cpu) (a : Word) (n : Nat) (d : Word) (m : Mem) :=
  write (spilled s a n d m) (arg s+48+40) a

def passed (b : Word) (s : Cpu) (a : Word) (n : Nat) (d : Word) (m : Mem) :=
  write (prepared s a n d m) (link s) (b+170)

def submit (b : Word) (s : Cpu) (a : Word) (n : Nat) (d : Word) (x : Entry) (m : Mem) :=
  let t := ({s with mem := passed b s a n d m} : Cpu)
  let u := (t.setReg .q .rsp (link s)).setReg .q .rsi (arg s+48)
  GSSendIds.X86_64.result (b-73680) u x.packet

def next (b : Word) (s : Cpu) (q : Request) (a : Word) (n : Nat) (d : Word) (x : Entry) (m : Mem) :=
  if eligible q a x then submit b s a n d x m else m

def result (b : Word) (s : Cpu) (q : Request) :=
  if active q then reference (submit b s) q q.start q.first q.rows (saved s) else saved s

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

structure RowAt (r : Rights) (b : Word) (s : Cpu) (q : Request) (a d : Word) (x : Entry) (n : Nat) (m : Mem) : Prop where
  fields : Row (read m) (ptr s) a d x
  tagR : r.read (ptr s+a) 8
  flagsR : r.read (ptr s+a+72) 8
  streamR : r.read (ptr s+a+80) 8
  memberR : r.read (ptr s+d) 8
  invoke : eligible q a x → ∀ u, AtCall s u (b-73680) (b+170) (ptr s) (arg s+48)
    (passed b s a n d m) → GSSendIds.X86_64.Boundary r (b-73680) u x.packet

def RowsAt (r : Rights) (b : Word) (s : Cpu) (q : Request) : Word → Word → List Entry → Mem → Prop
  | _, _, [], _ => True
  | a, d, x::xs, m => RowAt r b s q a d x (xs.length+1) m ∧
    RowsAt r b s q (a+184) (d+q.stride) xs (next b s q a (xs.length+1) d x m)

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 73680 ≤ b.toNat ∧ b.toNat + 221 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 160 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Header (read s.mem) (ptr s) (arg s) q
  cQuit : canonical (b+214) = true
  cSkip : canonical (b+194) = true
  cBack : canonical (b+56) = true
  cSend : canonical (b-73680) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + 196760 ≤ 2^64
  stateSpan : (ptr s).toNat + q.size ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 48 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, localBytes s a → ¬Region (ptr s) q.size a
  stateRights : ∀ i, i+8 ≤ q.size → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  reserved : ∀ x, localBytes s x → ¬edits s q x
  unaliased : ∀ x, Region (ptr s) q.size x → ¬Region (arg s) 196760 x
  depth : ∀ x, nested s x → ¬Region (ptr s) q.size x ∧ ¬Region (arg s) 196760 x
  thresholdR : r.read (ptr s+1168) 8
  startR : r.read (ptr s+1328) 8
  countR : r.read (ptr s+1336) 8
  lengthR : r.read (arg s) 8
  senderR : r.read (arg s+8) 8
  firstR : r.read (arg s+16) 8
  strideR : r.read (arg s+24) 8
  maskR : r.read (arg s+32) 8
  destW : r.write (arg s+48+40) 8
  rows : active q → RowsAt r b s q q.start q.first q.rows (saved s)

inductive Block where
  | code (a d : Word) (path : List (Fin 54))
  | transmit (x : Entry)

def Piece (r : Rights) (b : Word) (s : Cpu) (u v : Cpu) : Block → Prop
  | .code a d xs => Part r b s a d xs u v
  | .transmit x => ptr u = ptr s ∧ arg u = arg s+48 ∧ u.regs.rsp = link s ∧
      GSSendIds.X86_64.Boundary r (b-73680) u x.packet ∧ GSSendIds.X86_64.Run r (b-73680) u v x.packet

def Chain (r : Rights) (b : Word) (s u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s u w k ∧ Chain r b s w v ks

def gates (q : Request) (a d : Word) (x : Entry) : List Block :=
  .code a d senderPath ::
  if a = q.sender then [] else .code a d tagPath ::
  if tag x ≠ 1 then [] else .code a d flagsPath ::
  if caps x ≠ 10 then [] else .code a d streamPath ::
  if x.packet.push.outbound = -1 then [] else .code a d memberPath ::
  if sub x ≠ 3 then [] else [.code a d partialPath]

def delivery (q : Request) (a d : Word) (x : Entry) : List Block :=
  if eligible q a x then [.code a d sendPath,.transmit x,.code a d restorePath] else []

def scan (q : Request) : Word → Word → List Entry → List Block
  | a, d, [] => [.code a d testPath]
  | a, d, x::xs => .code a d testPath :: (gates q a d x ++ delivery q a d x ++
      (.code a d advancePath :: scan q (a+184) (d+q.stride) xs))

def route (q : Request) : List Block :=
  .code 0 0 startPath :: (if q.threshold = 0 then [] else [.code 0 0 thresholdPath]) ++
  (if active q then .code 0 0 beginScanPath :: scan q q.start q.first q.rows else []) ++
  [.code 0 0 exitPath]

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s s t (route q)

end Libp2p.GSIDontWant.X86_64
