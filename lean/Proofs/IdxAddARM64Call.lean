import Proofs.IdxAddARM64Loop
import Requirements.IdxAddARM64Equal

namespace Libp2p.IdxAdd.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def callSites (q : Request) (cells : Cells) :=
  startSites ++ probeSites (visits q cells) ++ endSites

theorem expected_eq (s : State) (q : Request) (cells : Cells) :
    expected s q cells = s.mem.write32 (output s q cells) q.value := by
  simp [expected, reference]

theorem finish {base : Word} {s t : State} {q : Request} {cells : Cells}
    (entry : CallBoundary base s q cells) (inv : Exit base s q t (target q cells)) :
    Located base t endSites ∧ (roll t endSites).pc = s.readReg64 .lr ∧
    (roll t endSites).readReg64 .x0 = 0#64 ∧ (roll t endSites).mem = expected s q cells ∧
    observePath t endSites = exitTrace base (output s q cells) := by
  have bound := entry.valid.search.last.2.1
  have image : HasImage base (s.mem.write32 (output s q cells) q.value) := by
    apply image_transport entry.code
    intro j
    apply write32_outside
    intro k eq
    exact entry.separateCode _ bound k ⟨j, eq.symm⟩
  have writeOK := entry.writeSlot _ bound
  unfold output at image
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [endSites, roll, stepEffect, write, observePath, Located, instructions, permitted,
      evalAddrMode, extendVal, inv.mem, inv.pc, inv.index, inv.value, inv.cursor, inv.link,
      inv.live, expected_eq, output, address, accesses, exitTrace, entry.code, writeOK,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), image, BitVec.add_assoc]

theorem call_execution {base : Word} {s : State} {q : Request} {cells : Cells}
    (entry : CallBoundary base s q cells) :
    let path := callSites q cells
    let f := roll s path
    Located base s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
      f.mem = expected s q cells ∧ ambient f = ambient s ∧
      ∀ r : BitVec 5, r ∉ ([0,1,2,3,4,5,6] : List (BitVec 5)) →
        f.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  obtain ⟨pre, inv, _⟩ := setup entry
  obtain ⟨loop, exit, _⟩ := scan entry inv entry.valid.search
  obtain ⟨tail, pc, zero, memory, _⟩ := finish entry exit
  refine ⟨(pre.append loop).append (by rw [roll_append]; exact tail), ?_, ?_, ?_, abi_roll s _⟩
  all_goals simp only [callSites, roll_append]; assumption

theorem public_observations {base : Word} {s : State} {q : Request} {cells : Cells}
    (entry : CallBoundary base s q cells) :
    observePath s (callSites q cells) = events base s q cells := by
  obtain ⟨_, inv, pre⟩ := setup entry
  obtain ⟨_, exit, loop⟩ := scan entry inv entry.valid.search
  obtain ⟨_, _, _, _, tail⟩ := finish entry exit
  rw [callSites, observe_append, observe_append, roll_append, pre, loop, tail]
  rfl

theorem call_size (q : Request) (cells : Cells) :
    (callSites q cells).length ≤ 6 * q.slots + 457 := by
  have length (n : Nat) : (roundsSites n).length = 7 * n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [roundsSites, List.length_append, ih]; change 7 + _ = _; omega
  have bound (path : List Nat) : (probeSites path).length ≤ 6 * path.length := by
    induction path with
    | nil => simp [probeSites]
    | cons i rest ih =>
      rw [probeSites]
      split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  have h := bound (visits q cells)
  have l := visits_length q cells
  simp only [callSites, startSites, endSites, List.length_append, length, List.length_cons, List.length_nil]
  omega

end Libp2p.IdxAdd.ARM64
