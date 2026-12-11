import Models.PeerOtherX86_64
import Models.VarintPutX86_64

namespace Libp2p.PeerOther.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

structure Rights where
  read : Val → Nat → Prop
  write : Val → Nat → Prop
  execute : Val → Nat → Prop

def permits (rights : Rights) (s : Cpu) (site : Nat) : Prop :=
  match site with
  | 0 => rights.read (s.regs.rdi + 1296) 8
  | 1 => rights.read (s.regs.rdi + 1304) 8
  | 2 => rights.read s.regs.rsi 8
  | 3 => rights.read (s.regs.rsi + 8) 8
  | 8 => rights.read (s.regs.rdi + s.regs.rax + 4) 4
  | 10 => rights.read (s.regs.rdi + s.regs.rax + 16) 8
  | 17 => rights.write s.regs.rdx 8
  | 19 => rights.read s.regs.rsp 8
  | _ => True

structure Branches (base : Val) : Prop where
  loop : canonical (base + 21#64) = true
  advance : canonical (base + 47#64) = true
  absent : canonical (base + 58#64) = true
  finish : canonical (base + 60#64) = true

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 20, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def TableAt (rights : Rights) (memory : Mem) (state : Val) (cursor : Nat) : List Entry → Prop
  | [] => True
  | entry :: rest =>
    let p := state + BitVec.ofNat 64 cursor
    ⟨(memory.readSize .d (p + 4#64)).setWidth 32, memory.readSize .q (p + 16#64)⟩ = entry ∧
    rights.read (p + 4#64) 4 ∧ rights.read (p + 16#64) 8 ∧
    TableAt rights memory state (cursor + stride) rest

/-- The accessible extents and actual caller return slot are provided separately from table metadata. -/
structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (extent table excluded : Nat) (rows : List Entry) : Prop where
  geometry : Geometry s.regs.rdi.toNat extent table rows.length
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : Branches base
  upper : base.toNat + image.length ≤ 2^64
  query : s.regs.rsi.toNat + 16 ≤ 2^64
  result : s.regs.rdx.toNat + 8 ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedResult : s.regs.rdx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  headerOffset : s.mem.readSize .q (s.regs.rdi + 1296) = BitVec.ofNat 64 table
  headerCount : s.mem.readSize .q (s.regs.rdi + 1304) = BitVec.ofNat 64 rows.length
  readOffset : rights.read (s.regs.rdi + 1296) 8
  readCount : rights.read (s.regs.rdi + 1304) 8
  readKey : rights.read s.regs.rsi 8
  readExclusion : rights.read (s.regs.rsi + 8) 8
  readReturn : rights.read s.regs.rsp 8
  writeResult : rights.write s.regs.rdx 8
  excludedRead : s.mem.readSize .q (s.regs.rsi + 8) = BitVec.ofNat 64 excluded
  excludedSlot : ∃ i : Fin rows.length, excluded = table + i.val * stride
  records : TableAt rights s.mem s.regs.rdi table rows
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  outputSeparate : ∀ a, Region s.regs.rdx 8 a →
    ¬Region base image.length a ∧ ¬Region s.regs.rdi extent a ∧
    ¬Region s.regs.rsi 16 a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let reg := s.regs
  let read := match i with
    | 0 => some (reg.rdi + 1296, 8)
    | 1 => some (reg.rdi + 1304, 8)
    | 2 => some (reg.rsi, 8)
    | 3 => some (reg.rsi + 8, 8)
    | 8 => some (reg.rdi + reg.rax + 4, 4)
    | 10 => some (reg.rdi + reg.rax + 16, 8)
    | 19 => some (reg.rsp, 8)
    | _ => none
  ⟨s.rip, instructions[i]!.len, read, if i = 17 then some (reg.rdx, 8) else none⟩

/-- Actual fetch and retirement up to the first normal return. -/
inductive FirstReturn (rights : Rights) (base stop : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : FirstReturn rights base stop s [] s
  | next {s final : Cpu} {trace : List Observation} (i : Fin 20)
      (beforeReturn : s.rip ≠ stop)
      (running : s.ms = none)
      (encoded : fetch base s = some instructions[i.val]!)
      (grant : permits rights s i.val)
      (executable : ∀ j : Fin instructions[i.val]!.len, rights.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : FirstReturn rights base stop (step instructions[i.val]! s) trace final) :
      FirstReturn rights base stop s (observationAt s i.val :: trace) final

end Libp2p.PeerOther.X86_64
