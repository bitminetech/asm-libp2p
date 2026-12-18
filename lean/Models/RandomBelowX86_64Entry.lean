import Models.RandomBelowX86_64Trace
import Models.RandomBelowBounds

namespace Libp2p.RandomBelow.X86_64
open X86 Crypto.X86_64

def digest (b : Word) (d r : Relocation) := RandomBlock.X86_64.sha (draw b d) r

def buffers (b : Val) (d r : Relocation) (s : Cpu) : Layout :=
  let p := s.regs.rsp - 40
  let child : RandomBlock.Layout :=
    ⟨⟨draw b d,95⟩,imageRegion (digest b d r),p,s.regs.rdi,p-8-72,512,80⟩
  ⟨⟨b,83⟩,child,s.regs.rsi,48⟩

def returningTo (s : Cpu) := s.mem.readSize .q s.regs.rsp

structure Entry (b : Val) (d r : Relocation) (s : Cpu) : Prop where
  valid : (buffers b d r s).Valid
  positive : 0 < (bound (buffers b d r s) (byteView s.mem)).toNat
  pc : s.rip = b
  live : s.ms = none
  aligned : s.regs.rsp.toNat % 16 = 8
  available : 632 ≤ s.regs.rsp.toNat
  code : codeAt b d s.mem
  random : RandomBlock.X86_64.codeAt (draw b d) r s.mem
  linked : ImageLoaded (digest b d r) s.mem
  textCanonical : ∀ p, (buffers b d r s).wrapper.Contains p → canonical p = true
  randomCanonical : ∀ p, (buffers b d r s).child.wrapper.Contains p → canonical p = true
  shaCanonical : ∀ p, (buffers b d r s).child.callee.Contains p → canonical p = true
  slotCanonical : ∀ p, (buffers b d r s).selection.Contains p → canonical p = true
  drbgCanonical : ∀ p, (buffers b d r s).child.input.Contains p → canonical p = true
  stackCanonical : ∀ p, (buffers b d r s).child.owned.Contains p → canonical p = true
  localCanonical : ∀ p, (buffers b d r s).localArea.Contains p → canonical p = true
  returnCanonical : canonical (returningTo s) = true
  returnText : ¬(buffers b d r s).wrapper.Contains (returningTo s)
  returnRandom : ¬(buffers b d r s).child.wrapper.Contains (returningTo s)
  returnSha : ¬(buffers b d r s).child.callee.Contains (returningTo s)

structure Ready (b : Val) (d r : Relocation) (s : Cpu) (t : Cpu) : Prop where
  pc : t.rip = draw b d
  live : t.ms = none
  sp : t.regs.rsp = (buffers b d r s).pack - 8
  drbg : t.regs.rdi = s.regs.rdi
  dst : t.regs.rsi = (buffers b d r s).pack
  link : t.mem.readSize .q t.regs.rsp = b + 17
  stable : Prepared (buffers b d r s) (byteView s.mem) (byteView t.mem)

end Libp2p.RandomBelow.X86_64
