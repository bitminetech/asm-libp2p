import Models.RandomBlockRISCV64Call
import Models.RandomBlockGeometry

namespace Libp2p.RandomBlock.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

def buffers (base : Addr) (imm : Relocation) (s : CPU) : Layout :=
  ⟨⟨base,68⟩, callerImage (sha base imm), s.reg 11, s.reg 10, s.reg 2 - 80,480,80⟩

def codeAt (base : Addr) (imm : Relocation) (m : Memory) : Prop :=
  ∀ i : Nat, i < 68 → m.read8 (base + word i) = (image imm)[i]!.toBitVec

structure Entry (base : Addr) (imm : Relocation) (s : CPU) (m : Machine) : Prop where
  pc : s.pc = base
  view : StateAgrees m s
  board : ScalarBoard m
  aligned : (s.reg 2).toNat % 16 = 0
  available : 560 ≤ (s.reg 2).toNat
  valid : (buffers base imm s).Valid
  access : (buffers base imm s).Access s.mem
  code : codeAt base imm s.mem
  wrapperAligned : base.toNat % 4 = 0
  wrapperRAM : RAMWindow base 68
  wrapperExec : s.mem.canExec base 68 = true
  wrapperRead : s.mem.canRead base 68 = true
  linked : ImageLoaded (sha base imm) s.mem
  imageAligned : (sha base imm).toNat % 8 = 0
  imageRAM : RAMWindow (sha base imm) Crypto.RISCV64.image.size
  imageRead : s.mem.canRead (sha base imm) Crypto.RISCV64.image.size = true
  textExecute : s.mem.canExec (sha base imm) (codeEnd + 2) = true
  imageReadOnly : ImageReadOnly (sha base imm) s.mem
  stackRAM : RAMWindow (buffers base imm s).owned.base 560
  drbgRAM : RAMWindow (s.reg 10) 40
  dstRAM : RAMWindow (s.reg 11) 32
  returnAligned : (s.reg 1).toNat % 2 = 0
  returnText : ¬(buffers base imm s).wrapper.Contains (s.reg 1)
  returnSha : ¬(buffers base imm s).callee.Contains (s.reg 1)

structure Ready (base : Addr) (imm : Relocation) (s t : CPU) : Prop where
  pc : t.pc = sha base imm
  sp : t.reg 2 = (buffers base imm s).pack
  ptr : t.reg 10 = (buffers base imm s).pack
  dst : t.reg 11 = s.reg 11
  link : t.reg 1 = base + 62
  stable : Rest (buffers base imm s) s.mem t.mem
  advanced : t.mem.read64 ((buffers base imm s).drbg+32) =
    nextCount (buffers base imm s) s.mem
  packed : Packed s.mem t.mem (buffers base imm s).pack (s.reg 10)

end Libp2p.RandomBlock.RISCV64
