import Proofs.FanoutClearTopicARM64Finish
import Requirements.FanoutClearTopicARM64Equal

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open MplexHeader.ARM64.Memory (Agree)

set_option maxRecDepth 12000

private theorem sameByte {m m' : Memory} {a : Addr} (same : m.cells a = m'.cells a)
    (b : Addr) (v : BitVec 8) : (m.write8 b v).cells a = (m'.write8 b v).cells a := by
  by_cases hit : a = b
  · subst b
    simp [Memory.write8, Memory.rawPerm, same]
  · simp [Memory.write8, hit, same]

private theorem wordsCongr (ws : List (Addr × Addr)) {m m' : Memory} {p : Addr} {len : Nat}
    (h : Agree m m' p len) :
    Agree (writeWords m ws) (writeWords m' ws) p len := by
  induction ws generalizing m m' with
  | nil => exact h
  | cons w rest ih =>
    apply ih
    intro a member
    unfold Memory.write64
    iterate 8 apply sameByte
    exact h a member

theorem finalMemoryOutside {base : Addr} {s t : State}
    (h : Header base s t (input s).peers) {p : Addr} {n : Nat}
    (aside : Disjoint p n (frame s) 80) :
    Agree (finished base s t).mem (expectedMemory s) p n := by
  change Agree t.mem _ _ _
  rw [h.memory]
  exact (localAgree _ aside).trans
    (wordsCongr _ (spilledAgree s 6 (by decide) aside))

theorem finalCount {base : Addr} {s t : State} (e : Entry base s)
    (h : Header base s t (input s).peers) :
    (finished base s t).mem.read64 (input s).countAddress = 0 := by
  have aside : Disjoint (input s).state (input s).bytes (frame s) 80 :=
    fun a state stack => e.frameState a stack state
  have read := ((finalMemoryOutside h aside).subspan (countFits e.geometry)).read64
  change (finished base s t).mem.read64 (input s).countAddress =
    (expectedMemory s).read64 (input s).countAddress at read
  rw [read]
  have expected := countAtStep e.geometry s.mem (fun _ _ => rfl) h.bounded
  simpa [expectedMemory, remainingDone] using expected

theorem finalStatus {base : Addr} {s t : State} (h : Header base s t (input s).peers) :
    (finished base s t).readReg64 .x0 = 0 ∧
    (finished base s t).pc = s.readReg64 .lr ∧
    (finished base s t).sp = s.sp ∧
    (finished base s t).status = .Running ∧
    (finished base s t).readReg64 .x29 = s.readReg64 .x29 ∧
    (finished base s t).readReg64 .lr = s.readReg64 .lr ∧
    (finished base s t).trace = s.trace := by
  exact ⟨rfl, rfl, rfl, h.running, rfl, rfl, h.trace⟩

end Libp2p.FanoutClearTopic.ARM64
