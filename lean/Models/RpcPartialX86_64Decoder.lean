import Models.RpcPartialCursor
import Models.RpcPartialX86_64Sites

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def Call.io (c : Call) := c.frame+144

def ScanEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ n, n ≤ c.a.q.bytes.length → ∀ t : Cpu, Same c s t.mem →
    t.rip = c.nextField → t.ms = none → t.regs.rsp = c.frame-8 →
    ret t = c.nextFieldRet →
    t.regs.rdi = c.a.chunk n → t.regs.rsi = c.io →
    PbNext.Valid (current c.a.q n) →
    PbNext.Inputs t.mem.read (read t.mem) (c.a.chunk n) c.io (current c.a.q n) →
    PbNext.X86_64.Boundary rights c.nextField t (current c.a.q n)

structure ScanRun (rights : Rights) (c : Call) (pos : Nat) (t u : Cpu) (xs : List PbNext.Label) : Prop where
  entry : PbNext.X86_64.Boundary rights c.nextField t (current c.a.q pos)
  schedule : PbNext.Schedule (current c.a.q pos) xs
  ran : PbNext.X86_64.Run rights c.nextField t u (current c.a.q pos)
  steps : PbNext.X86_64.Segment rights c.nextField t (PbNext.X86_64.events c.nextField t (current c.a.q pos) xs) u
  src : PbNext.X86_64.ptr t = c.a.chunk pos
  io : PbNext.X86_64.arg t = c.io
  stack : t.regs.rsp = c.frame-8

def parserEvent (c : Call) (pos : Nat) (n : Nat) (i : Fin 91) : Observation :=
  let read := match i.val with
    | 0 => some (c.io,8)
    | 2 => some (c.io+8,8)
    | 11 | 51 => some (PbNext.source (current c.a.q pos) (c.a.chunk pos)+word n,1)
    | 90 => some (c.frame-8,8)
    | _ => none
  let write := match i.val with
    | 83 => some (c.io,8)
    | 84 => some (c.io+8,8)
    | 85 => some (c.io+16,8)
    | 86 => some (c.io+24,8)
    | 87 => some (c.io+32,8)
    | 88 => some (c.io+40,8)
    | _ => none
  ⟨c.nextField+word PbNext.X86_64.offsets[i.val]!,PbNext.X86_64.instructions[i.val]!.len,read,write⟩

def parserTrace (c : Call) (pos : Nat) (xs : List PbNext.Label) :=
  PbNext.X86_64.startPath.map (parserEvent c pos 0) ++
  xs.flatMap (fun l => (PbNext.X86_64.path l.block).map (parserEvent c pos l.pos)) ++
  PbNext.X86_64.endPath.map (parserEvent c pos 0)

end Libp2p.RpcPartial.X86_64
