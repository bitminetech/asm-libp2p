import Models.ShuffleRISCV64Trace

namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

def block (b : Word) (d r : Relocation) := RandomBelow.RISCV64.draw (draw b d) r
def digest (b : Word) (d r f : Relocation) := RandomBelow.RISCV64.digest (draw b d) r f

def buffers (b : Word) (d r f : Relocation) (s : CPU) : Layout :=
  let stack := s.reg 2 - 48
  let p := stack - 48
  let child : RandomBlock.Layout :=
    ⟨⟨block b d r,68⟩,callerImage (digest b d r f),p,s.reg 12,p-80,480,80⟩
  let inner : RandomBelow.Layout := ⟨⟨draw b d,68⟩,child,stack,48⟩
  ⟨⟨b,84⟩,inner,s.reg 10,s.reg 11,
    (s.mem.read64 (s.reg 11)).toNat,(s.mem.read64 (s.reg 11+8)).toNat⟩

def codeAt (base : Addr) (imm : Relocation) (m : Memory) : Prop :=
  ∀ i : Nat, i < 84 → m.read8 (base + word i) = (image imm)[i]!.toBitVec

structure Entry (b : Word) (d r f : Relocation) (s : CPU) (m : Machine) : Prop where
  valid : (buffers b d r f s).Valid
  pc : s.pc = b
  view : StateAgrees m s
  board : ScalarBoard m
  aligned : (s.reg 2).toNat % 16 = 0
  available : 656 ≤ (s.reg 2).toNat
  access : (buffers b d r f s).Access s.mem
  code : codeAt b d s.mem
  wrapperAligned : b.toNat % 4 = 0
  wrapperRAM : RAMWindow b 84
  wrapperExec : s.mem.canExec b 84 = true
  wrapperRead : s.mem.canRead b 84 = true
  below : RandomBelow.RISCV64.codeAt (draw b d) r s.mem
  belowAligned : (draw b d).toNat % 4 = 0
  belowRAM : RAMWindow (draw b d) 68
  belowExec : s.mem.canExec (draw b d) 68 = true
  belowRead : s.mem.canRead (draw b d) 68 = true
  random : RandomBlock.RISCV64.codeAt (block b d r) f s.mem
  drawAligned : (block b d r).toNat % 4 = 0
  drawRAM : RAMWindow (block b d r) 68
  drawExec : s.mem.canExec (block b d r) 68 = true
  drawRead : s.mem.canRead (block b d r) 68 = true
  linked : ImageLoaded (digest b d r f) s.mem
  imageAligned : (digest b d r f).toNat % 8 = 0
  imageRAM : RAMWindow (digest b d r f) Crypto.RISCV64.image.size
  imageRead : s.mem.canRead (digest b d r f) Crypto.RISCV64.image.size = true
  textExecute : s.mem.canExec (digest b d r f) (codeEnd + 2) = true
  imageReadOnly : ImageReadOnly (digest b d r f) s.mem
  stackRAM : RAMWindow (buffers b d r f s).inner.child.owned.base 560
  drbgRAM : RAMWindow (s.reg 12) 40
  frameRAM : RAMWindow (buffers b d r f s).sp 48
  argsRAM : RAMWindow (s.reg 11) 16
  dataRAM : RAMWindow (s.reg 10) 262144
  localRAM : RAMWindow (buffers b d r f s).inner.pack 48
  returnAligned : (s.reg 1).toNat % 2 = 0
  returnText : ¬(buffers b d r f s).wrapper.Contains (s.reg 1)
  returnDraw : ¬(buffers b d r f s).inner.wrapper.Contains (s.reg 1)
  returnRandom : ¬(buffers b d r f s).inner.child.wrapper.Contains (s.reg 1)
  returnSha : ¬(buffers b d r f s).inner.child.callee.Contains (s.reg 1)

structure Ready (b : Addr) (d r f : Relocation) (s : CPU) (t : CPU) : Prop where
  pc : t.pc = draw b d
  sp : t.reg 2 = (buffers b d r f s).sp
  drbg : t.reg 10 = s.reg 12
  dst : t.reg 11 = (buffers b d r f s).sp
  link : t.reg 1 = b + 40
  stable : Delta (buffers b d r f s).Writes s.mem t.mem
  positive : 0 < (t.mem.read64 (buffers b d r f s).sp).toNat

end Libp2p.Shuffle.RISCV64
