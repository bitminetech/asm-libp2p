import Models.RpcPartialCursor
import Models.RpcPartialARM64Sites

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def Call.io (c : Call) := c.frame+144

def ScanEnvironment (c : Call) (s : State) :=
  ∀ n, n ≤ c.a.q.bytes.length → ∀ t : State, Same c s t.mem →
    t.pc = c.nextField → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = c.nextFieldRet →
    t.readReg64 .x0 = c.a.chunk n → t.readReg64 .x1 = c.io →
    PbNext.Valid (current c.a.q n) →
    PbNext.Inputs t.mem.read8 t.mem.read64 (c.a.chunk n) c.io (current c.a.q n) →
    PbNext.ARM64.CallBoundary c.nextField t (current c.a.q n)

structure ScanRun (c : Call) (pos : Nat) (t u : State) (xs : List PbNext.Label) : Prop where
  entry : PbNext.ARM64.CallBoundary c.nextField t (current c.a.q pos)
  schedule : PbNext.Schedule (current c.a.q pos) xs
  ran : PbNext.ARM64.Run c.nextField t u (current c.a.q pos)
  steps : PbNext.ARM64.Segment c.nextField t (PbNext.ARM64.events c.nextField t (current c.a.q pos) xs) u
  src : PbNext.ARM64.ptr t = c.a.chunk pos
  io : PbNext.ARM64.arg t = c.io

def parserEvent (c : Call) (pos : Nat) (n : Nat) (i : Fin 91) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.read (c.io) 8]
    | 2 => [.read (c.io+8) 8]
    | 11 | 51 => [.read (PbNext.source (current c.a.q pos) (c.a.chunk pos)+word n) 1]
    | 83 => [.write (c.io) 8]
    | 84 => [.write (c.io+8) 8]
    | 85 => [.write (c.io+16) 8]
    | 86 => [.write (c.io+24) 8]
    | 87 => [.write (c.io+32) 8]
    | 88 => [.write (c.io+40) 8]
    | _ => []
  (c.nextField+word (4*i.val),data)

def parserTrace (c : Call) (pos : Nat) (xs : List PbNext.Label) :=
  PbNext.ARM64.startPath.map (parserEvent c pos 0) ++
  xs.flatMap (fun l => (PbNext.ARM64.path l.block).map (parserEvent c pos l.pos)) ++
  PbNext.ARM64.endPath.map (parserEvent c pos 0)

end Libp2p.RpcPartial.ARM64
