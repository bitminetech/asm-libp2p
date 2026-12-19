import Models.ShuffleARM64Trace

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

def block (b : Word) (d r : Relocation) := RandomBelow.ARM64.draw (draw b d) r
def digest (b : Word) (d r f : Relocation) := RandomBelow.ARM64.digest (draw b d) r f

def buffers (b : Word) (d r f : Relocation) (s : State) : Layout :=
  let stack := s.sp - 48
  let p := stack - 64
  let child : RandomBlock.Layout :=
    ⟨⟨block b d r,84⟩,⟨digest b d r f,896⟩,p,s.readReg64 .x2,p-80,416,80⟩
  let inner : RandomBelow.Layout := ⟨⟨draw b d,92⟩,child,stack,64⟩
  ⟨⟨b,112⟩,inner,s.readReg64 .x0,s.readReg64 .x1,
    (s.mem.read64 (s.readReg64 .x1)).toNat,(s.mem.read64 (s.readReg64 .x1+8)).toNat⟩

structure Entry (b : Word) (d r f : Relocation) (s : State) : Prop where
  valid : (buffers b d r f s).Valid
  pc : s.pc = b
  running : s.status = .Running
  aligned : s.sp.toNat % 16 = 0
  available : 608 ≤ s.sp.toNat
  access : (buffers b d r f s).Access s.mem
  code : loaded b d s.mem
  below : RandomBelow.ARM64.loaded (draw b d) r s.mem
  random : RandomBlock.ARM64.loaded (block b d r) f s.mem
  linked : (program (digest b d r f)).CodeLoaded s.mem
  returnText : ¬(buffers b d r f s).wrapper.Contains (s.readReg64 .lr)
  returnDraw : ¬(buffers b d r f s).inner.wrapper.Contains (s.readReg64 .lr)
  returnRandom : ¬(buffers b d r f s).inner.child.wrapper.Contains (s.readReg64 .lr)
  returnSha : ¬(buffers b d r f s).inner.child.callee.Contains (s.readReg64 .lr)

structure Ready (b : Word) (d r f : Relocation) (s : State) (t : State) : Prop where
  pc : t.pc = draw b d
  live : t.status = .Running
  sp : t.sp = (buffers b d r f s).sp
  drbg : t.readReg64 .x0 = s.readReg64 .x2
  dst : t.readReg64 .x1 = (buffers b d r f s).sp
  link : t.readReg64 .lr = b + 64
  stable : Delta (buffers b d r f s).Writes s.mem t.mem
  positive : 0 < (t.mem.read64 (buffers b d r f s).sp).toNat

end Libp2p.Shuffle.ARM64
