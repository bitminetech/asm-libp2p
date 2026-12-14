import Proofs.QAckedRISCV64Execution
import Requirements.QAckedRISCV64Equal

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


open ShellPollSet.RISCV64 (patchWord_outside)

omit placement in
theorem outside (a : Address) (no : ¬ CanChange c p a) :
    (referenceState c p s saved).mem[a.toNat]? = s.mem[a.toNat]? := by
  have keep (m : Machine) (b v : Address) (w : Writable c b) :
      (patchWord m (p.physical b) v).mem[a.toNat]? = m.mem[a.toNat]? :=
    patchWord_outside _ _ _ _ (fun i hi eq => no ⟨b,w,i,hi,eq⟩)
  have spills : (stored c p s saved).mem[a.toNat]? = s.mem[a.toNat]? := by
    unfold stored
    generalize List.finRange 13 = ks
    induction ks generalizing s with
    | nil => rfl
    | cons k ks ih =>
      rw [List.foldl_cons,ih]
      exact keep _ _ _ (.inl ⟨slotOf k,rfl⟩)
  have words : (withOffset c p s saved).mem[a.toNat]? = s.mem[a.toNat]? :=
    (keep _ (c.slot 15) _ (.inl ⟨15,rfl⟩)).trans ((keep _ (c.slot 14) _ (.inl ⟨14,rfl⟩)).trans spills)
  by_cases miss : c.lookup.result = 0
  · simpa only [referenceState,changedWord,if_pos miss] using words
  · simp only [referenceState,changedWord,if_neg miss]
    exact (keep _ c.flight _ (.inr ⟨miss,rfl⟩)).trans words

theorem traceBound (c : Call) : (trace c).length ≤ 72 := by
  have len : (QStreamOf.RISCV64.path c.leaf).length ≤ 24 := by
    dsimp only [QStreamOf.RISCV64.path]
    split
    · split
      · split
        · split <;> decide
        · decide
      · decide
    · decide
  have last : (finishPath c).length ≤ 26 := by unfold finishPath;split <;> decide
  have start : setupPath.length = 22 := rfl
  simp only [trace,List.length_append,List.length_map]
  omega

omit placement in
theorem Post.abi (h : Post c p s t saved) : ABI c p s t saved :=
  ⟨h.stable,h.pc,h.stack,h.zero,h.regs⟩

omit placement in
theorem Post.result (h : Post c p s t saved) : Result c p s t saved :=
  ⟨h.zero,h.mem⟩

theorem termination : TerminationClaim := by
  intro c p s saved e
  obtain ⟨t,path,h⟩ := serial e
  exact ⟨t,path.run h.pc,h.pc,traceBound c⟩

end Libp2p.QAcked.RISCV64
