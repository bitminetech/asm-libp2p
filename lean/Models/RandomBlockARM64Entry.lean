import Models.RandomBlockARM64Call
import Models.RandomBlockGeometry

namespace Libp2p.RandomBlock.ARM64

open Crypto.ARM64.Imported

open Arm64
def buffers (base : Word) (imm : Relocation) (s : State) : Layout :=
  ⟨⟨base,84⟩, ⟨sha base imm,896⟩, s.readReg64 .x1, s.readReg64 .x0, s.sp - 80,416,80⟩

structure Entry (base : Word) (imm : Relocation) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  aligned : s.sp.toNat % 16 = 0
  available : 496 ≤ s.sp.toNat
  valid : (buffers base imm s).Valid
  access : (buffers base imm s).Access s.mem
  code : loaded base imm s.mem
  linked : (program (sha base imm)).CodeLoaded s.mem
  returnText : ¬(buffers base imm s).wrapper.Contains (s.readReg64 .lr)
  returnSha : ¬(buffers base imm s).callee.Contains (s.readReg64 .lr)

structure Ready (base : Word) (imm : Relocation) (s t : State) : Prop where
  pc : t.pc = sha base imm
  running : t.status = .Running
  sp : t.sp = (buffers base imm s).pack
  ptr : t.readReg64 .x0 = (buffers base imm s).pack
  dst : t.readReg64 .x1 = s.readReg64 .x1
  link : t.readReg64 .lr = base + 72
  stable : Rest (buffers base imm s) s.mem t.mem
  advanced : t.mem.read64 ((buffers base imm s).drbg+32) =
    nextCount (buffers base imm s) s.mem
  packed : Packed s.mem t.mem (buffers base imm s).pack (s.readReg64 .x0)

end Libp2p.RandomBlock.ARM64
