import Requirements.AllocSlotX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.StreamNewX86_64
import Requirements.StreamNew
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.StreamNew.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev out (s : Cpu) := s.regs.rdx
def frame (s : Cpu) := s.regs.rsp - 72
def link (s : Cpu) := frame s-8
def localBytes (s : Cpu) := Region (frame s) 72
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (link s) 8 a
def owned (s : Cpu) (q : Request) (a : Val) :=
  scratch s a ∨ Region (ptr s) q.extent a ∨ Region (out s) 8 a
def pair (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def saved (s : Cpu) := write (pair s) (frame s+16) (out s)
def fields (s : Cpu) (q : Request) :=
  write (write (saved s) (frame s+24) (word q.table.offset)) (frame s+32) (word q.table.heads.length)
def prepared (s : Cpu) (q : Request) := write (fields s q) (frame s+40) 368
def probe (b : Val) (s : Cpu) (q : Request) : Cpu :=
  let sub := Flags.sub .q s.regs.rsp 72 s.flags
  let address := Flags.add .q (conn q) (ptr s) sub
  let high := q.count >>> 8
  let fl := Flags.shiftFlags .shr .q q.count high 8 s.undefBit.1 s.undefBit.2.undefBit.1
    s.undefBit.2.undefBit.2.undefBit.1 address
  let t := s.undefBit.2.undefBit.2.undefBit.2
  let flags := Flags.logic .q (word q.table.heads.length) t.undefBit.1 (Flags.sub .q high 1 fl)
  {t.undefBit.2 with regs := {s.regs with rsp := link s, rsi := ptr s, rdi := frame s+24, rcx := high-1, rax := word q.table.heads.length}, rip := b-31840, mem := write (prepared s q) (link s) (b+88), flags := flags}
def reserve (b : Val) (s : Cpu) (q : Request) (m : Mem) :=
  AllocSlot.reference write (ptr s) (out s) q.table (write m (link s) (b+88))
def checked (b : Val) (s : Cpu) (q : Request) := reserve b s q (prepared s q)
def result (b : Val) (s : Cpu) (q : Request) :=
  reference write (ptr s) (out s) q (write (prepared s q) (link s) (b+88))

def slotRights (r : Rights) : AllocSlot.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 69, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 31840 ≤ b.toNat ∧ b.toNat + 326 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 80 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  c319 : canonical (b+319) = true
  cAlloc : canonical (b-31840) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + 24 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  actionSpan : (out s).toNat + 8 ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 24 a ∧ ¬Region s.regs.rsp 8 a
  buffers : ∀ a, Region (ptr s) q.extent a → ¬Region (out s) 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a ∧ ¬Region (out s) 8 a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  localR : r.read (arg s+16) 8
  flagsR : r.read (arg s) 8
  timeR : r.read (arg s+8) 8
  resultRights : r.read (out s) 8 ∧ r.write (out s) 8
  slotEntry : AllocSlot.X86_64.Boundary (slotRights r) (b-31840) (probe b s q) q.table

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.rsi,8)
    | 6 => some (s.regs.rcx+1528,8)
    | 10 => some (s.regs.rsi+1312,8)
    | 12 => some (s.regs.rsi+1320,8)
    | 18 => some (s.regs.rsp+16,8)
    | 19 => some (s.regs.rdx,8)
    | 22 => some (s.regs.rsp,8)
    | 23 => some (s.regs.rsp+8,8)
    | 26 => some (s.regs.rsi,8)
    | 29 => some (s.regs.rdi+1296,8)
    | 35 => some (s.regs.rsi+8,8)
    | 37 => some (s.regs.rsi+16,8)
    | 39 => some (s.regs.r8+16,8)
    | 46 => some (s.regs.r8+1520,8)
    | 48 => some (s.regs.rsp+24,8)
    | 55 => some (s.regs.r8+1528,8)
    | 68 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 3 => some (s.regs.rsp+16,8)
    | 11 => some (s.regs.rsp+24,8)
    | 14 => some (s.regs.rsp+32,8)
    | 15 => some (s.regs.rsp+40,8)
    | 17 => some (s.regs.rsp-8,8)
    | 34 => some (s.regs.rdx+8,8)
    | 36 => some (s.regs.rdx+16,8)
    | 38 => some (s.regs.rdx+24,8)
    | 40 => some (s.regs.rdx+56,8)
    | 41 => some (s.regs.rdx+64,8)
    | 42 => some (s.regs.rdx+72,8)
    | 43 => some (s.regs.rdx+88,8)
    | 44 => some (s.regs.rdx+96,8)
    | 45 => some (s.regs.rdx+120,8)
    | 47 => some (s.regs.rdx+112,8)
    | 54 => some (s.regs.r8+1520,8)
    | 57 => some (s.regs.r8+1528,8)
    | 65 => some (s.regs.rcx+120,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 69)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none


def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 69) : Observation :=
  let read := match i.val with
    | 4 => some (arg s,8)
    | 6 => some (ptr s+conn q+1528,8)
    | 10 => some (ptr s+1312,8)
    | 12 => some (ptr s+1320,8)
    | 18 => some (frame s+16,8)
    | 19 => some (out s,8)
    | 22 => some (frame s,8)
    | 23 => some (frame s+8,8)
    | 26 => some (arg s,8)
    | 29 => some (ptr s+1296,8)
    | 35 => some (arg s+8,8)
    | 37 => some (arg s+16,8)
    | 39 => some (ptr s+conn q+16,8)
    | 46 => some (ptr s+conn q+1520,8)
    | 48 => some (frame s+24,8)
    | 55 => some (ptr s+conn q+1528,8)
    | 68 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 3 => some (frame s+16,8)
    | 11 => some (frame s+24,8)
    | 14 => some (frame s+32,8)
    | 15 => some (frame s+40,8)
    | 17 => some (link s,8)
    | 34 => some (ptr s+slot q+8,8)
    | 36 => some (ptr s+slot q+16,8)
    | 38 => some (ptr s+slot q+24,8)
    | 40 => some (ptr s+slot q+56,8)
    | 41 => some (ptr s+slot q+64,8)
    | 42 => some (ptr s+slot q+72,8)
    | 43 => some (ptr s+slot q+88,8)
    | 44 => some (ptr s+slot q+96,8)
    | 45 => some (ptr s+slot q+120,8)
    | 47 => some (ptr s+slot q+112,8)
    | 54 => some (ptr s+conn q+1520,8)
    | 57 => some (ptr s+conn q+1528,8)
    | 65 => some (ptr s+previous q+120,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def startPath : List (Fin 69) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
def selectPath : List (Fin 69) := [18,19,20,21]
def publishPath : List (Fin 69) := [22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59]
def backPath : List (Fin 69) := [60,61,62,63,64,65]
def exitPath : List (Fin 69) := [66,67,68]

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 69)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ x y z v, Part r b s q startPath s (probe b s q) ∧
    AllocSlot.X86_64.Run (slotRights r) (b-31840) (probe b s q) x q.table ∧
    Part r b s q selectPath x y ∧
    (if slot q = 0 then y = z else Part r b s q publishPath y z) ∧
    (if slot q = 0 ∨ q.head = -1 then z = v else Part r b s q backPath z v) ∧
    Part r b s q exitPath v t

end Libp2p.StreamNew.X86_64
