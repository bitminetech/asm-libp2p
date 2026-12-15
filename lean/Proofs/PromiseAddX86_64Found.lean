import Proofs.PromiseAddX86_64Memory
import Requirements.PromiseAddX86_64Equal

namespace Libp2p.PromiseAdd.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

def foundSites : List Nat := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

theorem found {rights : Rights} {b : Val} {s t : Cpu} {q : Request} {p : Val}
    (entry : Boundary rights b s q) (inside : InTable s.regs.rsi p)
    (atPC : t.rip = b + 36) (running : t.ms = none)
    (input : t.regs.rdi = s.regs.rdi) (output : t.regs.rsi = p)
    (link : t.regs.rsp = s.regs.rsp) (same : t.mem = s.mem) :
    let f := roll t foundSites
    Located rights b t foundSites ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧
    Ready b s q f.mem ∧ f.mem = insert store p q s.mem ∧
    eventPath t foundSites = foundTrace b s.regs.rdi p s.regs.rsp := by
  have r0 : Ready b s q s.mem := ⟨entry.codeImage, rfl, fun _ _ => rfl⟩
  have f0 := r0.field entry 0 (by decide) (by decide)
  have g0 := entry.readInput 0 (by decide) (by decide)
  have w0 := entry.write p inside 0 (by decide) (by decide)
  have r1 := r0.store entry inside 0 (by decide) q.peer
  have f8 := r1.field entry 8 (by decide) (by decide)
  have g8 := entry.readInput 8 (by decide) (by decide)
  have f56 := r1.field entry 56 (by decide) (by decide)
  have g56 := entry.readInput 56 (by decide) (by decide)
  have w8 := entry.write p inside 8 (by decide) (by decide)
  have r2 := r1.store entry inside 8 (by decide) (q.now + q.delay)
  have f16 := r2.field entry 16 (by decide) (by decide)
  have g16 := entry.readInput 16 (by decide) (by decide)
  have w16 := entry.write p inside 16 (by decide) (by decide)
  have r3 := r2.store entry inside 16 (by decide) q.length
  have f24 := r3.field entry 24 (by decide) (by decide)
  have g24 := entry.readInput 24 (by decide) (by decide)
  have w24 := entry.write p inside 24 (by decide) (by decide)
  have r4 := r3.store entry inside 24 (by decide) q.id0
  have f32 := r4.field entry 32 (by decide) (by decide)
  have g32 := entry.readInput 32 (by decide) (by decide)
  have w32 := entry.write p inside 32 (by decide) (by decide)
  have r5 := r4.store entry inside 32 (by decide) q.id1
  have f40 := r5.field entry 40 (by decide) (by decide)
  have g40 := entry.readInput 40 (by decide) (by decide)
  have w40 := entry.write p inside 40 (by decide) (by decide)
  have r6 := r5.store entry inside 40 (by decide) q.id2
  have f48 := r6.field entry 48 (by decide) (by decide)
  have g48 := entry.readInput 48 (by decide) (by decide)
  have w48 := entry.write p inside 48 (by decide) (by decide)
  have r7 := r6.store entry inside 48 (by decide) q.id3
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Request.word] at f0 f8 f16 f24 f32 f40 f48 f56 g0 g8 g16 g24 g32 g40 g48 g56 w0 w8 w16 w24 w32 w40 w48 r1 r2 r3 r4 r5 r6 r7
  simp [foundSites, foundTrace, insert, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide,
      store, atPC, running, input, output, link, same, BitVec.add_assoc,
      f0, g0, w0, r0.code, f8, g8, f56,
      g56, w8, r1.code, f16, g16, w16, r2.code,
      f24, g24, w24, r3.code, f32, g32, w32,
      r4.code, f40, g40, w40, r5.code, f48, g48,
      w48, r6.code, r7.code, r7, entry.readReturn, r7.link, entry.canonicalRet]

end Libp2p.PromiseAdd.X86_64
