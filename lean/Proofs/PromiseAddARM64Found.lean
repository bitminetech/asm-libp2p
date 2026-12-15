import Proofs.PromiseAddARM64Memory
import Requirements.PromiseAddARM64Equal

namespace Libp2p.PromiseAdd.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

def foundSites : List Nat := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

theorem found {b : Word} {s t : State} {q : Request} {p : Word}
    (entry : CallBoundary b s q) (inside : InTable (s.readReg64 .x1) p)
    (atPC : t.pc = b + 40) (running : t.status = .Running)
    (input : t.readReg64 .x0 = (s.readReg64 .x0)) (output : t.readReg64 .x1 = p)
    (link : t.readReg64 .lr = s.readReg64 .lr) (same : t.mem = s.mem) :
    let f := roll t foundSites
    Located b t foundSites ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    Ready b s q f.mem ∧ f.mem = insert Memory.write64 p q s.mem ∧
    observePath t foundSites = foundTrace b (s.readReg64 .x0) p := by
  have r0 : Ready b s q s.mem := ⟨entry.code, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have f0 := r0.field entry 0 (by decide) (by decide)
  have w0 := entry.write p inside 0 (by decide) (by decide)
  have r1 := r0.store entry inside 0 (by decide) q.peer
  have f8 := r1.field entry 8 (by decide) (by decide)
  have f56 := r1.field entry 56 (by decide) (by decide)
  have w8 := entry.write p inside 8 (by decide) (by decide)
  have r2 := r1.store entry inside 8 (by decide) (q.now + q.delay)
  have f16 := r2.field entry 16 (by decide) (by decide)
  have w16 := entry.write p inside 16 (by decide) (by decide)
  have r3 := r2.store entry inside 16 (by decide) q.length
  have f24 := r3.field entry 24 (by decide) (by decide)
  have w24 := entry.write p inside 24 (by decide) (by decide)
  have r4 := r3.store entry inside 24 (by decide) q.id0
  have f32 := r4.field entry 32 (by decide) (by decide)
  have w32 := entry.write p inside 32 (by decide) (by decide)
  have r5 := r4.store entry inside 32 (by decide) q.id1
  have f40 := r5.field entry 40 (by decide) (by decide)
  have w40 := entry.write p inside 40 (by decide) (by decide)
  have r6 := r5.store entry inside 40 (by decide) q.id2
  have f48 := r6.field entry 48 (by decide) (by decide)
  have w48 := entry.write p inside 48 (by decide) (by decide)
  have r7 := r6.store entry inside 48 (by decide) q.id3
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Request.word] at f0 f8 f16 f24 f32 f40 f48 f56 w0 w8 w16 w24 w32 w40 w48 r1 r2 r3 r4 r5 r6 r7
  simp [foundSites, foundTrace, insert, Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes,
      atPC, running, input, output, link, same, BitVec.add_assoc,
      f0.1, f0.2, w0, r0.code, f8.1, f8.2, f56.1,
      f56.2, w8, r1.code, f16.1, f16.2, w16, r2.code,
      f24.1, f24.2, w24, r3.code, f32.1, f32.2, w32,
      r4.code, f40.1, f40.2, w40, r5.code, f48.1, f48.2,
      w48, r6.code, r7.code, r7, r1.grants, r2.grants, r3.grants, r4.grants, r5.grants, r6.grants]

end Libp2p.PromiseAdd.ARM64
