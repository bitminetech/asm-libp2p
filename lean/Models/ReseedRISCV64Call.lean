import Models.ReseedRISCV64
import Models.ReseedPack
import UpstreamSHA.Proofs.RISCV64.SailFullCall

namespace Libp2p.Reseed.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

/-- Grants at the SHA-256 entry, independent of the constructed ByteList. -/
structure Grants (base : BitVec 64) (s : CPU) : Prop where
  messageAligned : (s.reg 10).toNat % 8 = 0
  digestAligned : (s.reg 11).toNat % 8 = 0
  stackAligned : (s.reg 2).toNat % 16 = 0
  stackAvailable : 480 ≤ (s.reg 2).toNat
  returnAligned : (s.reg 1).toNat % 2 = 0
  inputValid : (callerInput s 88).Valid
  outputValid : (callerOutput s).Valid
  stackValid : (callerStack s).Valid
  imageValid : (callerImage base).Valid
  outputInput : (callerOutput s).Disjoint (callerInput s 88)
  outputStack : (callerOutput s).Disjoint (callerStack s)
  outputImage : (callerOutput s).Disjoint (callerImage base)
  stackInput : (callerStack s).Disjoint (callerInput s 88)
  stackImage : (callerStack s).Disjoint (callerImage base)
  inputRead : ∀ p, (callerInput s 88).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (callerStack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (callerStack s).Contains p → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, (callerOutput s).Contains p → s.mem.canWrite p 1 = true
  pc : s.pc = base
  loaded : ImageLoaded base s.mem
  imageAligned : base.toNat % 8 = 0
  imageRead : s.mem.canRead base Crypto.RISCV64.image.size = true
  textExecute : s.mem.canExec base codeEnd = true
  imageReadOnly : ImageReadOnly base s.mem

def Input (before : Arm64.Memory) (s : CPU) (entropy : BitVec 64) :=
  material before (s.reg 11) entropy

def Prepared (before : Arm64.Memory) (s : CPU) (entropy : BitVec 64) : Prop :=
  Packed before s.mem (s.reg 10) (s.reg 11) entropy

def Returned (s out : CPU) (m final : Machine) (msg : Crypto.Reference.ByteList) : Prop :=
  (runToReturn (callSteps 64)).run m = .ok true final ∧ StateAgrees final out ∧
  SystemRegistersAgree m final ∧ CallResult s out msg ∧ FrameResult s out

end Libp2p.Reseed.RISCV64
