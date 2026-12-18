import Reference.ShellFlush
import Proofs.ShellMoveARM64Equal
import Proofs.PeerEvictARM64Memory

namespace Libp2p.ShellFlush.ARM64
open Arm64 Copy.ARM64
open PeerEvict.ARM64 (Stable writeByteReadable cellByteWrite)
open VarintLength.ARM64 (write8_perm write8_allPerm)
open PeerRelease.ARM64 (Contains)

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {P : Word → Prop}

theorem storeByteStable (m : Memory) (p : Word) (v : BitVec 8) (ok : P p) :
    Stable P m (m.write8 p v) := by
  refine ⟨fun a => write8_perm m p a v,fun _ _ h => writeByteReadable m p v h,
    fun _ _ => by simp only [Memory.canWrite,write8_allPerm],?_⟩
  intro a away
  exact cellByteWrite _ _ _ _ (fun h => away (h.symm ▸ ok))

theorem localStep (base : Word) (s : State) (i : Site)
    (allowed : ∀ a ∈ accessAt s i, a.write = true → ∀ j < a.count, P (a.address + word j)) :
    Stable P s.mem ((program base).evalInst instructions[i.val]! s).mem := by
  obtain ⟨i,hi⟩ := i
  change i < 46 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  all_goals
    simp [instructions,Program.evalInst,execInstWithSvc,checkAddrSPAligned,evalAddrMode,
      AddrMode.baseReg,checkRegSPAligned,extendVal,State.advancePC,State.setPC,State.setStatus,
      State.setMem,State.setPState,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
      RegFile.read,RegFile.write,execAddSubImm,execAddSubShift,execMoveWide,execLogicalShift]
    all_goals repeat' split <;> simp only [State.advancePC,State.setPC,State.setStatus,State.setMem,State.writeReg64]
    all_goals try exact Stable.refl _ _
  · apply (Stable.refl P s.mem).word
    rintro _ ⟨j,rfl⟩
    exact allowed ⟨s.readReg64 .x2,8,true⟩ (by simp [accessAt,instructions,MemWidth.bytes]) rfl j.val j.isLt
  · apply storeByteStable
    have h := allowed ⟨s.readReg64 .x2,1,true⟩ (by simp [accessAt,instructions,MemWidth.bytes]) rfl 0 (Nat.zero_lt_succ 0)
    simpa [word,State.readReg64,Reg.x2,RegFile.read] using h

theorem localRun {b : Word} {s t : State} {trail : List Event} (run : Observed b trail s t)
    (allowed : ∀ ev ∈ trail, ∀ a ∈ ev.2, a.write = true → ∀ j < a.count, P (a.address + word j)) :
    Stable P s.mem t.mem := by
  induction run with
  | done => exact Stable.refl _ _
  | @step v u last i rest one tail ih =>
    cases one with
    | exec =>
      have first := localStep b v i (allowed _ (List.mem_cons_self ..))
      rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)] at first
      have next := ih (fun ev h => allowed ev (List.mem_cons_of_mem _ h))
      exact ⟨fun a => (next.1 a).trans (first.1 a),
        fun a k ha => next.2.1 _ _ (first.2.1 a k ha),
        fun a k => (next.2.2.1 a k).trans (first.2.2.1 a k),
        fun a ha => (next.2.2.2 a ha).trans (first.2.2.2 a ha)⟩

end Libp2p.ShellFlush.ARM64
