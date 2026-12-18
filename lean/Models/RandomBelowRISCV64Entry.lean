import Models.RandomBelowRISCV64Trace
import Models.RandomBelowBounds

namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

def digest (b : Word) (d r : Relocation) := RandomBlock.RISCV64.sha (draw b d) r

def buffers (b : Addr) (d r : Relocation) (s : CPU) : Layout :=
  let p := s.reg 2 - 48
  let child : RandomBlock.Layout :=
    ⟨⟨draw b d,68⟩,callerImage (digest b d r),p,s.reg 10,p-80,480,80⟩
  ⟨⟨b,68⟩,child,s.reg 11,48⟩

def codeAt (base : Addr) (imm : Relocation) (m : Memory) : Prop :=
  ∀ i : Nat, i < 68 → m.read8 (base + word i) = (image imm)[i]!.toBitVec

structure Entry (b : Addr) (d r : Relocation) (s : CPU) (m : Machine) : Prop where
  valid : (buffers b d r s).Valid
  positive : 0 < (bound (buffers b d r s) s.mem).toNat
  pc : s.pc = b
  view : StateAgrees m s
  board : ScalarBoard m
  aligned : (s.reg 2).toNat % 16 = 0
  available : 608 ≤ (s.reg 2).toNat
  access : (buffers b d r s).Access s.mem
  code : codeAt b d s.mem
  wrapperAligned : b.toNat % 4 = 0
  wrapperRAM : RAMWindow b 68
  wrapperExec : s.mem.canExec b 68 = true
  wrapperRead : s.mem.canRead b 68 = true
  random : RandomBlock.RISCV64.codeAt (draw b d) r s.mem
  drawAligned : (draw b d).toNat % 4 = 0
  drawRAM : RAMWindow (draw b d) 68
  drawExec : s.mem.canExec (draw b d) 68 = true
  drawRead : s.mem.canRead (draw b d) 68 = true
  linked : ImageLoaded (digest b d r) s.mem
  imageAligned : (digest b d r).toNat % 8 = 0
  imageRAM : RAMWindow (digest b d r) Crypto.RISCV64.image.size
  imageRead : s.mem.canRead (digest b d r) Crypto.RISCV64.image.size = true
  textExecute : s.mem.canExec (digest b d r) (codeEnd + 2) = true
  imageReadOnly : ImageReadOnly (digest b d r) s.mem
  stackRAM : RAMWindow (buffers b d r s).child.owned.base 560
  drbgRAM : RAMWindow (s.reg 10) 40
  slotRAM : RAMWindow (s.reg 11) 8
  localRAM : RAMWindow (buffers b d r s).pack 48
  returnAligned : (s.reg 1).toNat % 2 = 0
  returnText : ¬(buffers b d r s).wrapper.Contains (s.reg 1)
  returnRandom : ¬(buffers b d r s).child.wrapper.Contains (s.reg 1)
  returnSha : ¬(buffers b d r s).child.callee.Contains (s.reg 1)

structure Ready (b : Addr) (d r : Relocation) (s : CPU) (t : CPU) : Prop where
  pc : t.pc = draw b d
  sp : t.reg 2 = (buffers b d r s).pack
  drbg : t.reg 10 = s.reg 10
  dst : t.reg 11 = (buffers b d r s).pack
  link : t.reg 1 = b + 12
  stable : Prepared (buffers b d r s) s.mem t.mem

end Libp2p.RandomBelow.RISCV64
