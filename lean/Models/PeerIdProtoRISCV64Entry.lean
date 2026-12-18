import Models.PeerIdProtoRISCV64Call
import Models.PeerIdProtoGeometry

namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

def buffers (base : Addr) (imm : Relocation) (s : CPU) : Layout :=
  ⟨⟨base,116⟩, callerImage (sha base imm), s.reg 11, s.reg 10, s.reg 2 - 16,480,16⟩

def codeAt (base : Addr) (imm : Relocation) (m : Memory) : Prop :=
  ∀ i : Nat, i < 116 → m.read8 (base + word i) = (image imm)[i]!.toBitVec

structure Entry (base : Addr) (imm : Relocation) (s : CPU) (m : Machine) : Prop where
  pc : s.pc = base
  view : StateAgrees m s
  board : ScalarBoard m
  aligned : (s.reg 2).toNat % 16 = 0
  available : 496 ≤ (s.reg 2).toNat
  header : Header s.mem (s.reg 10)
  valid : (buffers base imm s).Valid
  access : (buffers base imm s).Access s.mem
  code : codeAt base imm s.mem
  wrapperAligned : base.toNat % 4 = 0
  wrapperRAM : RAMWindow base 116
  wrapperExec : s.mem.canExec base 116 = true
  wrapperRead : s.mem.canRead base 116 = true
  linked : ImageLoaded (sha base imm) s.mem
  imageAligned : (sha base imm).toNat % 8 = 0
  imageRAM : RAMWindow (sha base imm) Crypto.RISCV64.image.size
  imageRead : s.mem.canRead (sha base imm) Crypto.RISCV64.image.size = true
  textExecute : s.mem.canExec (sha base imm) (codeEnd + 2) = true
  imageReadOnly : ImageReadOnly (sha base imm) s.mem
  stackRAM : RAMWindow (buffers base imm s).owned.base 496
  transcriptRAM : RAMWindow (s.reg 10) 152
  dstRAM : RAMWindow (s.reg 11) 56
  returnAligned : (s.reg 1).toNat % 2 = 0
  returnText : ¬(buffers base imm s).wrapper.Contains (s.reg 1)
  returnSha : ¬(buffers base imm s).callee.Contains (s.reg 1)

structure Ready (base : Addr) (imm : Relocation) (s t : CPU) : Prop where
  pc : t.pc = sha base imm
  sp : t.reg 2 = (buffers base imm s).pack
  ptr : t.reg 10 = (buffers base imm s).transcript
  key : t.reg 11 = (buffers base imm s).key
  link : t.reg 1 = base + 108
  stable : Stable (buffers base imm s) s.mem t.mem
  packed : Packed s.mem t.mem (buffers base imm s).transcript (s.reg 10)

end Libp2p.PeerIdProto.RISCV64
