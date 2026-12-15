import Proofs.AllocSlotARM64Loop
import Requirements.AllocSlotARM64Equal

namespace Libp2p.AllocSlot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false


def callSites (q : Request) := [0,1,2] ++ loopSites q (slots q)

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s [0,1,2] ∧ Invariant b s (roll s [0,1,2]) (BitVec.ofNat 64 q.offset) q.heads.length q ∧
    observePath s [0,1,2] = [(b, [.read (s.readReg64 .x0) 8]), ((b + 4), [.read ((s.readReg64 .x0)+8) 8]), ((b + 8), [.read ((s.readReg64 .x0)+16) 8])] := by
  have r0 := entry.readInput 0 rfl (by decide)
  have r1 := entry.readInput 8 rfl (by decide)
  have r2 := entry.readInput 16 rfl (by decide)
  obtain ⟨a,c,d⟩ := entry.fields
  simp at r0 r1 r2 c d
  refine ⟨?_,?_,?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show s.readReg64 .xzr = 0#64 from rfl, entry.code, BitVec.add_assoc,
    entry.start,entry.running,r0,r1,r2,a,c,d]

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s q f.mem ∧ observePath s path = events b s q := by
  obtain ⟨pre,inv,trace⟩ := setup entry
  obtain ⟨tail,observed,⟨⟨pc,result⟩,memory,ready⟩⟩ :=
    scan_table entry q.heads inv 0 (first _).symm (Nat.zero_add _) entry.table
  dsimp only [callSites,events,publicTrace,slots]
  rw [roll_append, observe_append, trace, observed]
  exact ⟨pre.append tail,pc,result,memory,ready,rfl⟩

theorem call_size (q : Request) (v : Valid q) : (callSites q).length ≤ 11 * q.heads.length + 1270 := by
  have words (n : Nat) : (clearSites n).length = 6*n + 7 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [clearSites,ih];omega
  have loop (flags : List Bool) : (loopSites q flags).length ≤ 11*flags.length+1267 := by
    induction flags with
    | nil => simp [loopSites]
    | cons flag rest ih =>
      have limit := v.2.2.1
      cases flag <;> simp [loopSites,foundSites,words] <;> omega
  have h := loop (slots q)
  have len : (slots q).length = q.heads.length := by simp [slots]
  rw [len] at h
  simp only [callSites, List.length_append, List.length_cons, List.length_nil]
  omega

end Libp2p.AllocSlot.ARM64
