import Models.RandomBelowARM64Trace
import Models.RandomBelowBounds

namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported

def digest (b : Word) (d r : Relocation) := RandomBlock.ARM64.sha (draw b d) r

def buffers (b : Word) (d r : Relocation) (s : State) : Layout :=
  let p := s.sp - 64
  let child : RandomBlock.Layout :=
    ⟨⟨draw b d,84⟩,⟨digest b d r,896⟩,p,s.readReg64 .x0,p-80,416,80⟩
  ⟨⟨b,92⟩,child,s.readReg64 .x1,64⟩

structure Entry (b : Word) (d r : Relocation) (s : State) : Prop where
  valid : (buffers b d r s).Valid
  positive : 0 < (bound (buffers b d r s) s.mem).toNat
  pc : s.pc = b
  running : s.status = .Running
  aligned : s.sp.toNat % 16 = 0
  available : 560 ≤ s.sp.toNat
  access : (buffers b d r s).Access s.mem
  code : loaded b d s.mem
  random : RandomBlock.ARM64.loaded (draw b d) r s.mem
  linked : (program (digest b d r)).CodeLoaded s.mem
  returnText : ¬(buffers b d r s).wrapper.Contains (s.readReg64 .lr)
  returnRandom : ¬(buffers b d r s).child.wrapper.Contains (s.readReg64 .lr)
  returnSha : ¬(buffers b d r s).child.callee.Contains (s.readReg64 .lr)

structure Ready (b : Word) (d r : Relocation) (s : State) (t : State) : Prop where
  pc : t.pc = draw b d
  live : t.status = .Running
  sp : t.sp = (buffers b d r s).pack
  drbg : t.readReg64 .x0 = s.readReg64 .x0
  dst : t.readReg64 .x1 = (buffers b d r s).pack
  link : t.readReg64 .lr = b + 24
  stable : Prepared (buffers b d r s) s.mem t.mem

end Libp2p.RandomBelow.ARM64
