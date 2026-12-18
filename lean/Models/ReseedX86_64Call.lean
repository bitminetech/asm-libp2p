import Models.ReseedX86_64
import Models.ReseedPack
import UpstreamSHA.Proofs.X86_64.NativeEqual

namespace Libp2p.Reseed.X86_64

open Crypto.X86_64

/-- Grants at the SHA-256 entry, independent of the constructed ByteList. -/
structure Grants (base : BitVec 64) (s : X86.Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = base
  loaded : ImageLoaded base s.mem
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  inputAligned : (s.regs.get .rdi).toNat % 8 = 0
  inputValid : (inputRegion s 88).Valid
  outputValid : (outputRegion s).Valid
  stackValid : (stackRegion s).Valid
  imageValid : (imageRegion base).Valid
  inputStack : (inputRegion s 88).Disjoint (stackRegion s)
  imageStack : (imageRegion base).Disjoint (stackRegion s)
  stackOutput : (stackRegion s).Disjoint (outputRegion s)
  imageOutput : (imageRegion base).Disjoint (outputRegion s)
  inputOutput : (inputRegion s 88).Disjoint (outputRegion s)
  imageCanonical : ∀ p, (imageRegion base).Contains p → X86.canonical p = true
  returnCanonical : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

def Input (before : Arm64.Memory) (s : X86.Cpu) (entropy : BitVec 64) :=
  material before (s.regs.get .rsi) entropy

def Prepared (before : Arm64.Memory) (s : X86.Cpu) (entropy : BitVec 64) : Prop :=
  Packed before (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) entropy

def Returned (base : BitVec 64) (s out : X86.Cpu) (msg : Crypto.Reference.ByteList) : Prop :=
  returnAt base (callSteps 64) s = some out ∧ CallResult s out msg ∧
    ObservedExecution base s (callEvents base s msg) out

end Libp2p.Reseed.X86_64
