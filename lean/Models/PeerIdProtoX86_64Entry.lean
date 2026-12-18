import Models.PeerIdProtoX86_64Call
import Models.PeerIdProtoGeometry

namespace Libp2p.PeerIdProto.X86_64

open Crypto.X86_64

open X86
def buffers (base : Val) (imm : Relocation) (s : Cpu) : Layout :=
  ⟨⟨base,100⟩, imageRegion (sha base imm), s.regs.rsi, s.regs.rdi, s.regs.rsp - 8,512,16⟩

def codeAt (base : Val) (imm : Relocation) (m : Mem) : Prop :=
  ∀ i : Nat, i < 100 → m.read (base + word i) = (image imm)[i]!.toBitVec

def returningTo (s : Cpu) := s.mem.readSize .q s.regs.rsp

structure Entry (base : Val) (imm : Relocation) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  aligned : s.regs.rsp.toNat % 16 = 8
  available : 520 ≤ s.regs.rsp.toNat
  header : Header (byteView s.mem) s.regs.rdi
  valid : (buffers base imm s).Valid
  code : codeAt base imm s.mem
  linked : ImageLoaded (sha base imm) s.mem
  textCanonical : ∀ p, (buffers base imm s).wrapper.Contains p → canonical p = true
  shaCanonical : ∀ p, (buffers base imm s).callee.Contains p → canonical p = true
  dstCanonical : ∀ p, (buffers base imm s).temporary.Contains p → canonical p = true
  transcriptCanonical : ∀ p, (buffers base imm s).input.Contains p → canonical p = true
  stackCanonical : ∀ p, (buffers base imm s).owned.Contains p → canonical p = true
  returnCanonical : canonical (returningTo s) = true
  returnText : ¬(buffers base imm s).wrapper.Contains (returningTo s)
  returnSha : ¬(buffers base imm s).callee.Contains (returningTo s)

structure Ready (base : Val) (imm : Relocation) (s t : Cpu) : Prop where
  pc : t.rip = sha base imm
  live : t.ms = none
  sp : t.regs.rsp = (buffers base imm s).pack - 8
  ptr : t.regs.rdi = (buffers base imm s).transcript
  key : t.regs.rsi = (buffers base imm s).key
  link : t.mem.readSize .q t.regs.rsp = base + 95
  stable : Stable (buffers base imm s) (byteView s.mem) (byteView t.mem)
  packed : Packed (byteView s.mem) (byteView t.mem) (buffers base imm s).transcript s.regs.rdi

end Libp2p.PeerIdProto.X86_64
