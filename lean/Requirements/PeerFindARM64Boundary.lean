import Models.PeerFindARM64Contract

namespace Libp2p.PeerFind.ARM64
open Arm64
open MplexHeader (Disjoint)
open Discv5.Baseline (Region)

def frame (s : State) := s.sp + 0xffffffffffffff60#64
def startSlot (s : State) (table : Nat) := s.readReg64 .x0 + BitVec.ofNat 64 table

structure Boundary (base : Address) (s : State) (extent table : Nat) (id : PeerID)
    (es : List Entry) : Prop where
  pc : s.pc = site base 0
  live : s.status = .Running
  align : s.spAligned = true
  stack : StackGrant (frame s) s.mem
  code : CodeGrant base (frame s) s.mem
  imageFit : base.toNat + 196 ≤ 2^64
  calleesFit : 30928 + 144 ≤ base.toNat
  returnFit : Region.Valid ⟨s.readReg64 .lr,4⟩
  returnExec : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlign : (s.readReg64 .lr).toNat % 4 = 0
  returnSelf : ∀ i : Fin words.length, s.readReg64 .lr ≠ site base i.val
  returnCmp : ∀ i, s.readReg64 .lr ≠ ByteComparison.ARM64.pcAt (compareAt base) i
  returnEq : ∀ i, s.readReg64 .lr ≠
    ByteEquality.ARM64.pcAt (ByteComparison.ARM64.callee (compareAt base)) i
  layout : Geometry (s.readReg64 .x0).toNat extent table es.length
  lengthFit : Region.Valid ⟨s.readReg64 inputLength,8⟩
  lengthAlign : (s.readReg64 inputLength).toNat % 8 = 0
  outputFit : Region.Valid ⟨s.readReg64 output,8⟩
  outputAlign : (s.readReg64 output).toNat % 8 = 0
  readLength : s.mem.canRead (s.readReg64 inputLength) 8 = true
  readTable : s.mem.canRead (s.readReg64 .x0 + 1328#64) 8 = true
  readCount : s.mem.canRead (s.readReg64 .x0 + 1336#64) 8 = true
  writeOutput : s.mem.canWrite (s.readReg64 output) 8 = true
  tableHeader : s.mem.read64 (s.readReg64 .x0 + 1328#64) = BitVec.ofNat 64 table
  countHeader : (s.mem.read64 (s.readReg64 .x0 + 1336#64)).toNat = es.length
  records : Records (frame s) (startSlot s table) s.mem es
  queryGrant : IDGrant (frame s) (s.readReg64 .x1) s.mem
  queryID : StoresID s.mem (s.readReg64 .x1) (s.mem.read64 (s.readReg64 inputLength)) id
  stackState : Disjoint (s.readReg64 .x0) extent (below (frame s)) 176
  stackLength : Disjoint (s.readReg64 inputLength) 8 (below (frame s)) 176
  stackOutput : Disjoint (s.readReg64 output) 8 (below (frame s)) 176
  stackReturn : Disjoint (s.readReg64 .lr) 4 (below (frame s)) 176
  outputState : Disjoint (s.readReg64 .x0) extent (s.readReg64 output) 8
  outputQuery : Disjoint (s.readReg64 .x1) 48 (s.readReg64 output) 8
  outputLength : Disjoint (s.readReg64 inputLength) 8 (s.readReg64 output) 8
  outputCode : Disjoint base 196 (s.readReg64 output) 8
  outputCmp : Disjoint (compareAt base) 92 (s.readReg64 output) 8
  outputEq : Disjoint (ByteComparison.ARM64.callee (compareAt base)) 144 (s.readReg64 output) 8
  outputReturn : Disjoint (s.readReg64 .lr) 4 (s.readReg64 output) 8

end Libp2p.PeerFind.ARM64
