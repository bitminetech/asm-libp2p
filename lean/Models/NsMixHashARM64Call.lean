import Models.NsMixHashARM64
import Models.NsMixHashPack
import UpstreamSHA.Proofs.ARM64.NativeEqual

namespace Libp2p.NsMixHash.ARM64

open Crypto.ARM64.Imported

/-- Grants at the SHA-256 entry, independent of the constructed ByteList. -/
structure Grants (base : BitVec 64) (s : Arm64.State) : Prop where
  messageAligned : (s.readReg64 .x0).toNat % 8 = 0
  digestAligned : (s.readReg64 .x1).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  stackAvailable : 416 ≤ s.sp.toNat
  inputValid : (callerInput s 65592).Valid
  outputValid : (callerOutput s).Valid
  stackValid : (callerStack s).Valid
  imageValid : (callerImage base).Valid
  outputInput : (callerOutput s).Disjoint (callerInput s 65592)
  outputStack : (callerOutput s).Disjoint (callerStack s)
  outputImage : (callerOutput s).Disjoint (callerImage base)
  stackInput : (callerStack s).Disjoint (callerInput s 65592)
  stackImage : (callerStack s).Disjoint (callerImage base)
  inputRead : ∀ p, (callerInput s 65592).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (callerStack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (callerStack s).Contains p → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, (callerOutput s).Contains p → s.mem.canWrite p 1 = true
  pc : s.pc = base
  running : s.status = .Running
  loaded : (program base).CodeLoaded s.mem

def Input (before : Arm64.Memory) (s : Arm64.State) (transcript : BitVec 64) :=
  material before (s.readReg64 .x1) transcript

def Prepared (before : Arm64.Memory) (s : Arm64.State) (transcript : BitVec 64) : Prop :=
  Packed before s.mem (s.readReg64 .x0) (s.readReg64 .x1) transcript

def Returned (base : BitVec 64) (s out : Arm64.State) (msg : Crypto.Reference.ByteList) : Prop :=
  runToReturn (program base) (512 + 4000 * ((msg.bytes.size + 8) / 64 + 1)) s = some out ∧ Arm64.Steps (program base) s out ∧
  returnStable out = returnStable s ∧ nonvolatile out = nonvolatile s ∧
  out.sp = s.sp ∧ out.pc = s.readReg64 .x30 ∧ out.readReg64 .x0 = 0 ∧ out.status = .Running ∧
  (∀ p, 416 ≤ (p - entryStack s).toNat → 32 ≤ (p - s.readReg64 .x1).toNat →
    out.mem.cells p = s.mem.cells p) ∧
  AccessPath (wholeCallCode msg.bytes.size) s ∧
  ∃ observations, runWordsObserved (wholeCallCode msg.bytes.size) s = some (out, observations)

end Libp2p.NsMixHash.ARM64
