import Proofs.QEvDropARM64EnterCopy

namespace Libp2p.QEvDrop.ARM64

open Arm64

theorem through_copy {base original records accepted}
    (e : Entry base original records accepted) :
    ∃ scanned t,
      let ready := prepareState base original scanned records accepted 29
      Retires base (setupTrace base original ++ scanTrace base (partAddress original) 0 records accepted ++
        prepareTrace base original ++ copyTrace base original records accepted) original t ∧
      t.pc = resume base ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
      Copy.ARM64.Preserves ready t ∧
      ready.mem = preparedMemory original records accepted ∧
      Copy.ARM64.Shadow t.mem
        (Copy.reference (Copy.ARM64.byteView ready.mem)
          (sourceAddress original records accepted).toNat (partAddress original).toNat
          (retainedCount records accepted)) ∧
      (∀ address, t.mem.perm address = ready.mem.perm address) ∧
      t.mem = Copy.ARM64.mixedMemory ready.mem (sourceAddress original records accepted)
        (partAddress original) (retainedCount records accepted) ∧ ready.sp = frame original ∧
      scanned = roll (setupState base original records accepted 6) (scanSites records accepted) := by
  obtain ⟨scanned, scan, position, running, memory, list, stack, bytes, skipped, scanState⟩ :=
    scan_to_copy_setup (setup_loopAt e)
  have p : AtPrepare base original scanned records accepted := by
    refine ⟨position, running, memory.trans rfl, stack.trans rfl, list.trans rfl, bytes.trans rfl, ?_⟩
    simpa only [Nat.zero_add] using skipped
  obtain ⟨descriptor, _, state, link, _, _, readyStack, prepared⟩ := prepared_at_copy p
  obtain ⟨t, copied, next, live, status, abi, reference, permissions, exactMemory⟩ :=
    copy_linked e.valid (enter_copy e p) descriptor state (prepared_read_job p) link
  exact ⟨scanned, t, ((setup_exec e).append scan |>.append (prepare_exec e p)).append copied,
    next, live, status, abi, prepared, reference, permissions, exactMemory, readyStack, scanState⟩

end Libp2p.QEvDrop.ARM64
