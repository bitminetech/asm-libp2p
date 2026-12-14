import Proofs.QEvDropARM64ScanPath

namespace Libp2p.QEvDrop.ARM64

open Arm64

private theorem scan_grant_and_event (s : State) (i : Fin 31)
    (range : 6 ≤ i.val ∧ i.val ≤ 12) (allowed : scanPermit i.val s) :
    granted s instructions[i.val]! ∧
    observed s instructions[i.val]! = eventView (scanAccess i.val s) := by
  obtain ⟨i, bound⟩ := i
  have possibilities : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by
    simp only at range
    omega
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [instructions, granted, observed, eventView, scanAccess]
  have read := allowed rfl
  simp [AddrMode.baseReg, evalAddrMode, extendVal, cursorAddress] at read ⊢
  exact read

theorem scanRun_as_wrapper {base : Addr} {s t : State} {events}
    (run : ScanRun base s events t) :
    Retires base (events.map eventView) s t := by
  induction run with
  | done => exact .done
  | next step tail ih =>
    cases step with
    | fetched i range pc running fetched grant =>
      obtain ⟨allowed, event⟩ := scan_grant_and_event _ i range grant
      change Retires _ (eventView (scanAccess i.val _) :: _) _ _
      rw [← event]
      exact .next (.caller i running pc fetched allowed) ih

theorem scan_to_copy_setup {base s part cursor accepted records}
    (entry : LoopAt base s part cursor accepted records) :
    ∃ t, Retires base (scanTrace base part cursor records accepted) s t ∧
      t.pc = site base 13 ∧ t.status = .Running ∧ t.mem = s.mem ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.sp = s.sp ∧ t.readReg64 .x4 = s.readReg64 .x4 ∧
      t.readReg64 .x3 = BitVec.ofNat 64 (cursor + removed records accepted) ∧
      t = roll s (scanSites records accepted) := by
  obtain ⟨located, finish⟩ := scan_execution entry
  obtain ⟨pc, live, mem, state, sp, size, removed⟩ := finish
  refine ⟨_, ?_, pc, live, mem, state, sp, size, removed, rfl⟩
  rw [← scan_trace entry]
  exact scanRun_as_wrapper (run_located located)

end Libp2p.QEvDrop.ARM64
