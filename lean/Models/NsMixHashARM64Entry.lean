import Models.NsMixHashARM64Call
import Models.NsMixHashGeometry

namespace Libp2p.NsMixHash.ARM64

open Crypto.ARM64.Imported

open Arm64
def buffers (base : Word) (imm : Relocation) (s : State) : Layout :=
  ⟨⟨base,36⟩, ⟨sha base imm,896⟩, s.readReg64 .x1, s.readReg64 .x0, s.sp - 16,416,16⟩

structure Entry (base : Word) (imm : Relocation) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  aligned : s.sp.toNat % 16 = 0
  available : 432 ≤ s.sp.toNat
  header : Header s.mem (s.readReg64 .x0)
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
  ptr : t.readReg64 .x0 = (buffers base imm s).transcript
  key : t.readReg64 .x1 = s.readReg64 .x1
  link : t.readReg64 .lr = base + 28
  stable : Stable (buffers base imm s) s.mem t.mem
  packed : Packed s.mem t.mem (buffers base imm s).transcript (s.readReg64 .x1) (s.readReg64 .x0)

end Libp2p.NsMixHash.ARM64
