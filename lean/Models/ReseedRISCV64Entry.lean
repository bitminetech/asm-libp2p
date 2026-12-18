import Models.ReseedRISCV64Call
import Models.ReseedGeometry

namespace Libp2p.Reseed.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

def buffers (base : Addr) (imm : Relocation) (s : CPU) : Layout :=
  ⟨⟨base,80⟩, callerImage (sha base imm), s.reg 11, s.reg 10, s.reg 2 - 96,480,96⟩

def codeAt (base : Addr) (imm : Relocation) (m : Memory) : Prop :=
  ∀ i : Nat, i < 80 → m.read8 (base + word i) = (image imm)[i]!.toBitVec

structure Entry (base : Addr) (imm : Relocation) (s : CPU) (m : Machine) : Prop where
  pc : s.pc = base
  view : StateAgrees m s
  board : ScalarBoard m
  aligned : (s.reg 2).toNat % 16 = 0
  available : 576 ≤ (s.reg 2).toNat
  valid : (buffers base imm s).Valid
  access : (buffers base imm s).Access s.mem
  code : codeAt base imm s.mem
  wrapperAligned : base.toNat % 4 = 0
  wrapperRAM : RAMWindow base 80
  wrapperExec : s.mem.canExec base 80 = true
  wrapperRead : s.mem.canRead base 80 = true
  linked : ImageLoaded (sha base imm) s.mem
  imageAligned : (sha base imm).toNat % 8 = 0
  imageRAM : RAMWindow (sha base imm) Crypto.RISCV64.image.size
  imageRead : s.mem.canRead (sha base imm) Crypto.RISCV64.image.size = true
  textExecute : s.mem.canExec (sha base imm) (codeEnd + 2) = true
  imageReadOnly : ImageReadOnly (sha base imm) s.mem
  stackRAM : RAMWindow (buffers base imm s).owned.base 576
  entropyRAM : RAMWindow (s.reg 10) 32
  keyRAM : RAMWindow (s.reg 11) 32
  returnAligned : (s.reg 1).toNat % 2 = 0
  returnText : ¬(buffers base imm s).wrapper.Contains (s.reg 1)
  returnSha : ¬(buffers base imm s).callee.Contains (s.reg 1)

structure Ready (base : Addr) (imm : Relocation) (s t : CPU) : Prop where
  pc : t.pc = sha base imm
  sp : t.reg 2 = (buffers base imm s).pack
  ptr : t.reg 10 = (buffers base imm s).pack
  key : t.reg 11 = s.reg 11
  link : t.reg 1 = base + 74
  stable : Stable (buffers base imm s) s.mem t.mem
  packed : Packed s.mem t.mem (buffers base imm s).pack (s.reg 11) (s.reg 10)

end Libp2p.Reseed.RISCV64
