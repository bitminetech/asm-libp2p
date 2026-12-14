import Requirements.AppStreamARM64
import Proofs.StreamARM64Setup

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (write8_allPerm)
open Slot.ARM64 (x2)

set_option maxHeartbeats 120000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

def afterSave (s : State) : Memory :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s + 8) (s.readReg64 .lr)

theorem frame_delta (s : State) : frame s = wholeFrame s + 48#64 := by
  unfold frame Stream.ARM64.frame wholeFrame
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem frameNat (s : State) (enough : 48 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 48 := by
  have h := BitVec.toNat_sub_of_le (show 48#64 ≤ s.sp from enough)
  rw [BitVec.sub_eq_add_neg] at h
  exact h

theorem appFrameApart {s : State} {a : Val} {n : Nat}
    (apart : Disjoint a n (wholeFrame s) 96) : Disjoint a n (frame s) 48 := by
  intro p ha hs
  rw [frame_delta] at hs
  exact apart p ha (subspan (offset := 48) (size := 48) (by decide) hs)

theorem saveAgree (s : State) {a : Val} {n : Nat}
    (apart : Disjoint a n (frame s) 48) : Agree (afterSave s) s.mem a n := by
  unfold afterSave
  have dis (offset : Nat) (within : offset + 8 ≤ 48) :
      Disjoint a n (frame s + BitVec.ofNat 64 offset) 8 :=
    fun p ha hp => apart p ha (subspan within hp)
  have atZero : Disjoint a n (frame s) 8 := by simpa using dis 0 (by decide)
  exact (Agree.write64 (fun _ _ => rfl) (dis 8 (by decide))).trans
    (Agree.write64 (fun _ _ => rfl) atZero)

theorem prefixAgree (s : State) {a : Val} {n : Nat}
    (apart : Disjoint a n (frame s) 48) : Agree (prefixMemory s) s.mem a n := by
  have dis (offset : Nat) (within : offset + 8 ≤ 48) :
      Disjoint a n (frame s + BitVec.ofNat 64 offset) 8 :=
    fun p ha hp => apart p ha (subspan within hp)
  unfold prefixMemory
  dsimp only
  exact (Agree.write64 (fun _ _ => rfl) (dis 24 (by decide))).trans
    ((Agree.write64 (fun _ _ => rfl) (dis 16 (by decide))).trans (saveAgree s apart))

theorem prefix_canRead (s : State) (p : Val) (n : Nat) (h : s.mem.canRead p n = true) :
    (prefixMemory s).canRead p n = true := by
  unfold prefixMemory
  iterate 4 apply write64_canRead
  exact h

theorem prefix_canWrite (s : State) (p : Val) (n : Nat) :
    (prefixMemory s).canWrite p n = s.mem.canWrite p n := by
  simp only [prefixMemory, Memory.write64, Memory.canWrite, write8_allPerm]

theorem appImageAgree {base : Val} {m n : Memory} (has : HasImage base m)
    (agreement : Agree n m base 76) : HasImage base n := by
  intro i
  obtain ⟨align, exec, word⟩ := has i
  have here := agreement.subspan (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨align, here.canExec.trans exec, here.read32.trans word⟩

theorem setupRetire {base : Val} {s t : State} {event : Access} (i : Fin 19)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i) (permit : granted s instructions[i.val]!)
    (step : (program base).evalInst instructions[i.val]! s = t)
    (obs : observed s instructions[i.val]! = event) : Step base s t event := by
  subst t event
  exact .app i running pc (pc ▸ fetch loaded i) permit


end Libp2p.AppStream.ARM64
