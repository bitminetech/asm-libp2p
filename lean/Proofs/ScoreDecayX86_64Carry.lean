import Proofs.ScoreDecayX86_64Invoke
namespace Libp2p.ScoreDecay.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem metaRead (e : Boundary r b s q v) (_st : Stable (owned s q) s.mem t.mem)
    (snap : Snapshot q w (view s t.mem)) {n : Nat} {value : Word} (field : Meta q n value) :
    read t.mem (ptr s+word n) = value ∧
    r.read (ptr s+word n) 8 :=
  ⟨snap.control field,(e.stateRights n (e.valid.control field).2).1⟩

def Same (t u : Cpu) :=

  u.ms = none ∧ u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 ∧
  u.regs.r14 = t.regs.r14 ∧ u.regs.r15 = t.regs.r15 ∧ u.mxcsr = t.mxcsr ∧ u.xmm = t.xmm

theorem keep {t u : Cpu} (d : Frame s q t w) (h : Same t u)
    (st : Stable (Rest s q) (pair s) u.mem) (snap : Snapshot q w (view s u.mem)) :
    Frame s q u w := by
  obtain ⟨run,h12,h13,h14,h15,fp,vec⟩ := h
  refine ⟨st,snap,run,⟨h12.trans d.kept.1,h13.trans d.kept.2.1,h14.trans d.kept.2.2.1,
    h15.trans d.kept.2.2.2⟩,?_,?_⟩
  · unfold Decay.X86_64.fpEnvironment
    rw [fp]; exact d.fp
  · intro i hi
    have h := d.vectors i hi
    unfold Cpu.getXmm at *
    rw [vec]
    exact h

theorem keepSame {t u : Cpu} (d : Frame s q t w)
    (h : Same t u) (mem : u.mem = t.mem) : Frame s q u w :=
  keep d h (mem.symm ▸ d.stable) (mem.symm ▸ d.data)

theorem keepLink (e : Boundary r b s q v) {t u : Cpu} (d : Frame s q t w)
    (h : Same t u) {back : Word} (mem : u.mem = write t.mem (link s) back) : Frame s q u w := by
  apply keep d h
  · rw [mem]; exact pushLink d.stable
  · rw [mem]; exact pushFields e back d.data

def Progress (r : Rights) (b : Word) (s : Cpu) (q : Request) (v : Store) (k : Edge) :=
  k.ok q → ∀ t w, Inv b s q v (k.src q) t w →
    ∃ u, Piece r b s q k w t u ∧ Inv b s q v (k.dst q) u (k.update q decay w)

end Libp2p.ScoreDecay.X86_64
