import Models.ShuffleX86_64Trace

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

def block (b : Word) (d r : Relocation) := RandomBelow.X86_64.draw (draw b d) r
def digest (b : Word) (d r f : Relocation) := RandomBelow.X86_64.digest (draw b d) r f

def buffers (b : Word) (d r f : Relocation) (s : Cpu) : Layout :=
  let stack := s.regs.rsp - 40
  let p := stack - 8 - 40
  let child : RandomBlock.Layout :=
    ⟨⟨block b d r,95⟩,imageRegion (digest b d r f),p,s.regs.rdx,p-8-72,512,80⟩
  let inner : RandomBelow.Layout := ⟨⟨draw b d,83⟩,child,stack,48⟩
  ⟨⟨b,101⟩,inner,s.regs.rdi,s.regs.rsi,
    ((byteView s.mem).read64 (s.regs.rsi)).toNat,((byteView s.mem).read64 (s.regs.rsi+8)).toNat⟩

def returningTo (s : Cpu) := s.mem.readSize .q s.regs.rsp

structure Entry (b : Word) (d r f : Relocation) (s : Cpu) : Prop where
  valid : (buffers b d r f s).Valid
  pc : s.rip = b
  live : s.ms = none
  aligned : s.regs.rsp.toNat % 16 = 8
  available : 680 ≤ s.regs.rsp.toNat
  code : codeAt b d s.mem
  below : RandomBelow.X86_64.codeAt (draw b d) r s.mem
  random : RandomBlock.X86_64.codeAt (block b d r) f s.mem
  linked : ImageLoaded (digest b d r f) s.mem
  textCanonical : ∀ p, (buffers b d r f s).wrapper.Contains p → canonical p = true
  belowCanonical : ∀ p, (buffers b d r f s).inner.wrapper.Contains p → canonical p = true
  dataCanonical : ∀ p, (buffers b d r f s).peers.Contains p → canonical p = true
  argsCanonical : ∀ p, (buffers b d r f s).args.Contains p → canonical p = true
  frameCanonical : ∀ p, (buffers b d r f s).stack.Contains p → canonical p = true
  randomCanonical : ∀ p, (buffers b d r f s).inner.child.wrapper.Contains p → canonical p = true
  shaCanonical : ∀ p, (buffers b d r f s).inner.child.callee.Contains p → canonical p = true
  slotCanonical : ∀ p, (buffers b d r f s).inner.selection.Contains p → canonical p = true
  drbgCanonical : ∀ p, (buffers b d r f s).inner.child.input.Contains p → canonical p = true
  stackCanonical : ∀ p, (buffers b d r f s).inner.child.owned.Contains p → canonical p = true
  localCanonical : ∀ p, (buffers b d r f s).inner.localArea.Contains p → canonical p = true
  returnCanonical : canonical (returningTo s) = true
  returnText : ¬(buffers b d r f s).wrapper.Contains (returningTo s)
  returnDraw : ¬(buffers b d r f s).inner.wrapper.Contains (returningTo s)
  returnRandom : ¬(buffers b d r f s).inner.child.wrapper.Contains (returningTo s)
  returnSha : ¬(buffers b d r f s).inner.child.callee.Contains (returningTo s)

structure Ready (b : Val) (d r f : Relocation) (s : Cpu) (t : Cpu) : Prop where
  pc : t.rip = draw b d
  live : t.ms = none
  sp : t.regs.rsp = (buffers b d r f s).sp - 8
  drbg : t.regs.rdi = s.regs.rdx
  dst : t.regs.rsi = (buffers b d r f s).sp
  link : t.mem.readSize .q t.regs.rsp = b + 57
  stable : Delta (buffers b d r f s).Writes (byteView s.mem) (byteView t.mem)
  positive : 0 < ((byteView t.mem).read64 (buffers b d r f s).sp).toNat

end Libp2p.Shuffle.X86_64
