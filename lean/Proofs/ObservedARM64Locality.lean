import Proofs.ObservedARM64

namespace Libp2p.Observed.ARM64

open Arm64
open Libp2p.VarintPut.ARM64
  (patchState applyStateWrites applyStateWrites_append read64_patch canRead_patch write8_allPerm
    write64_commute_patch write8_commute fetch_patch patch_setPC)

structure Access where
  write : Bool
  address : BitVec 64
  width : Nat

def accesses (s : State) : Instr → List Access
  | .ldr .W64 .X64 false _ (.Offset r off) => [⟨false, s.readReg64 r + off, 8⟩]
  | .ldp .W64 false _ _ (.Offset r off) =>
      [⟨false, s.readReg64 r + off, 8⟩, ⟨false, s.readReg64 r + off + 8, 8⟩]
  | .stp .W64 _ _ (.Offset r off) =>
      [⟨true, s.readReg64 r + off, 8⟩, ⟨true, s.readReg64 r + off + 8, 8⟩]
  | .stp .W64 _ _ (.PostIndex r _) => [⟨true, s.readReg64 r, 8⟩, ⟨true, s.readReg64 r + 8, 8⟩]
  | .str .X64 _ (.Offset r off) => [⟨true, s.readReg64 r + off, 8⟩]
  | .str .W32 _ (.PostIndex r _) => [⟨true, s.readReg64 r, 4⟩]
  | .str .B8 _ (.PostIndex r _) => [⟨true, s.readReg64 r, 1⟩]
  | _ => []

def Grant (s : State) (entry : Access) : Prop :=
  if entry.write then s.mem.canWrite entry.address entry.width = true
  else s.mem.canRead entry.address entry.width = true

def Granted (s : State) (inst : Instr) : Prop := ∀ access ∈ accesses s inst, Grant s access

def AccessApart (s : State) (inst : Instr) (peer : BitVec 64) : Prop :=
  ∀ access ∈ accesses s inst, ∀ i < access.width, access.address + BitVec.ofNat 64 i ≠ peer

private theorem access_peer (s : State) (inst : Instr) (a : BitVec 64) (b : BitVec 8) :
    accesses (patchState s a b) inst = accesses s inst := by
  unfold patchState accesses
  split <;> rfl

private theorem writable_peer (s : State) (a p : BitVec 64) (b : BitVec 8) (n : Nat)
    (grant : s.mem.canWrite p n = true) : (patchState s a b).mem.canWrite p n = true := by
  change (s.mem.write8 a b).canWrite p n = true
  simpa only [Memory.canWrite, write8_allPerm] using grant

private theorem readable_peer (s : State) (a p : BitVec 64) (b : BitVec 8)
    (grant : s.mem.canRead p 8 = true) (apart : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    (patchState s a b).mem.canRead p 8 = true := by
  change (s.mem.write8 a b).canRead p 8 = true
  rwa [canRead_patch _ _ _ _ apart]

private theorem load_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (target : Reg) (selector : Bool) (off : BitVec 64)
    (grant : s.mem.canRead (s.readReg64 (if selector then .x1 else .x0) + off) 8 = true)
    (apart : ∀ i : Fin 8, s.readReg64 (if selector then .x1 else .x0) + off + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst (.ldr .W64 .X64 false target (.Offset (if selector then .x1 else .x0) off))
      (patchState s a b) =
    patchState ((program base).evalInst
      (.ldr .W64 .X64 false target (.Offset (if selector then .x1 else .x0) off)) s) a b := by
  rw [eval_load _ _ target selector off (readable_peer _ _ _ _ grant apart), eval_load _ _ _ _ _ grant]
  change ((s.setMem (s.mem.write8 a b)).writeReg64 _ ((s.mem.write8 a b).read64 (s.readReg64 (if selector then .x1 else .x0) + off))).advancePC = _
  rw [read64_patch _ _ _ _ apart]
  cases target <;> rfl

private theorem load_pair_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (grant1 : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true)
    (grant2 : s.mem.canRead (s.readReg64 .x0 + 16 + 8) 8 = true)
    (apart1 : ∀ i : Fin 8, s.readReg64 .x0 + 16 + BitVec.ofNat 64 i.val ≠ a)
    (apart2 : ∀ i : Fin 8, s.readReg64 .x0 + 16 + 8 + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst (.ldp .W64 false .x8 .x9 (.Offset .x0 16)) (patchState s a b) =
      patchState ((program base).evalInst (.ldp .W64 false .x8 .x9 (.Offset .x0 16)) s) a b := by
  rw [eval_load_pair _ _ _ _ _ (readable_peer _ _ _ _ grant1 apart1)
      (readable_peer _ _ _ _ grant2 apart2), eval_load_pair _ _ _ _ _ grant1 grant2]
  change (((s.setMem (s.mem.write8 a b)).writeReg64 .x8 ((s.mem.write8 a b).read64 (s.readReg64 .x0 + 16))).writeReg64
    .x9 ((s.mem.write8 a b).read64 (s.readReg64 .x0 + 16 + 8))).advancePC = _
  rw [read64_patch _ _ _ _ apart1, read64_patch _ _ _ _ apart2]
  rfl

private theorem word_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (source : Reg) (off : BitVec 64) (grant : s.mem.canWrite (s.readReg64 .x0 + off) 8 = true)
    (apart : ∀ i : Fin 8, a ≠ s.readReg64 .x0 + off + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.str .X64 source (.Offset .x0 off)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 source (.Offset .x0 off)) s) a b := by
  rw [eval_store_word _ _ _ _ (writable_peer _ _ _ _ _ grant), eval_store_word _ _ _ _ grant]
  change (s.setMem ((s.mem.write8 a b).write64 (s.readReg64 .x0 + off) (s.readReg64 source))).advancePC = _
  rw [write64_commute_patch _ _ _ _ _ apart]
  rfl

private theorem byte_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (source : Reg) (grant : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (apart : a ≠ s.readReg64 .x2) :
    (program base).evalInst (.str .B8 source (.PostIndex .x2 1)) (patchState s a b) =
      patchState ((program base).evalInst (.str .B8 source (.PostIndex .x2 1)) s) a b := by
  rw [eval_store_byte _ _ _ (writable_peer _ _ _ _ _ grant), eval_store_byte _ _ _ grant]
  change ((s.setMem ((s.mem.write8 a b).write8 (s.readReg64 .x2) _)).writeReg64 .x2 (s.readReg64 .x2 + 1)).advancePC = _
  rw [write8_commute _ _ _ _ _ apart]
  rfl

private theorem write32_commute_patch (m : Memory) (p a : BitVec 64) (v : BitVec 32) (b : BitVec 8)
    (apart : ∀ i : Fin 4, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.write8 a b).write32 p v = (m.write32 p v).write8 a b := by
  have h0 := apart 0
  change a ≠ p + 0#64 at h0
  have h1 := apart 1
  change a ≠ p + 1#64 at h1
  have h2 := apart 2
  change a ≠ p + 2#64 at h2
  have h3 := apart 3
  change a ≠ p + 3#64 at h3
  simp only [Memory.write32, write8_commute _ a (p + 0#64) b _ h0,
    write8_commute _ a (p + 1#64) b _ h1,
    write8_commute _ a (p + 2#64) b _ h2,
    write8_commute _ a (p + 3#64) b _ h3]

private theorem ipv4_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (grant : s.mem.canWrite (s.readReg64 .x2) 4 = true)
    (apart : ∀ i : Fin 4, a ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.str .W32 .x8 (.PostIndex .x2 4)) (patchState s a b) =
      patchState ((program base).evalInst (.str .W32 .x8 (.PostIndex .x2 4)) s) a b := by
  rw [eval_store_ipv4 _ _ (writable_peer _ _ _ _ _ grant), eval_store_ipv4 _ _ grant]
  change ((s.setMem ((s.mem.write8 a b).write32 (s.readReg64 .x2) _)).writeReg64 .x2 (s.readReg64 .x2 + 4)).advancePC = _
  rw [write32_commute_patch _ _ _ _ _ apart]
  rfl

private theorem ipv6_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (grant1 : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (grant2 : s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true)
    (apart1 : ∀ i : Fin 8, a ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val)
    (apart2 : ∀ i : Fin 8, a ≠ s.readReg64 .x2 + 8 + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.stp .W64 .x8 .x9 (.PostIndex .x2 16)) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 .x8 .x9 (.PostIndex .x2 16)) s) a b := by
  rw [eval_store_ipv6 _ _ (writable_peer _ _ _ _ _ grant1) (writable_peer _ _ _ _ _ grant2), eval_store_ipv6 _ _ grant1 grant2]
  change ((s.setMem (((s.mem.write8 a b).write64 (s.readReg64 .x2) _).write64
    (s.readReg64 .x2 + 8) _)).writeReg64 .x2 (s.readReg64 .x2 + 16)).advancePC = _
  rw [write64_commute_patch _ _ _ _ _ apart1, write64_commute_patch _ _ _ _ _ apart2]
  rfl

private theorem zero_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (grant1 : s.mem.canWrite (s.readReg64 .x0 + 8) 8 = true)
    (grant2 : s.mem.canWrite (s.readReg64 .x0 + 8 + 8#64) 8 = true)
    (apart1 : ∀ i : Fin 8, a ≠ s.readReg64 .x0 + 8 + BitVec.ofNat 64 i.val)
    (apart2 : ∀ i : Fin 8, a ≠ s.readReg64 .x0 + 8 + 8#64 + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x0 8)) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x0 8)) s) a b := by
  rw [eval_zero_output _ _ (writable_peer _ _ _ _ _ grant1) (writable_peer _ _ _ _ _ grant2), eval_zero_output _ _ grant1 grant2]
  change (s.setMem (((s.mem.write8 a b).write64 (s.readReg64 .x0 + 8) 0).write64
    (s.readReg64 .x0 + 8 + 8#64) 0)).advancePC = _
  rw [write64_commute_patch _ _ _ _ _ apart1, write64_commute_patch _ _ _ _ _ apart2]
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem exec_peer (base : BitVec 64) (s : State) (inst : Instr) (a : BitVec 64) (b : BitVec 8)
    (site : inst ∈ instructions) (grant : Granted s inst) (apart : AccessApart s inst a) :
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply load_peer base s a b .x6 true 0
    · exact grant ⟨false, s.readReg64 .x1 + 0, 8⟩ (by simp [accesses])
    · intro j; exact apart ⟨false, s.readReg64 .x1 + 0, 8⟩ (by simp [accesses]) j.val j.isLt
  · apply load_peer base s a b .x3 false 0
    · exact grant ⟨false, s.readReg64 .x0 + 0, 8⟩ (by simp [accesses])
    · intro j; exact apart ⟨false, s.readReg64 .x0 + 0, 8⟩ (by simp [accesses]) j.val j.isLt
  · apply load_peer base s a b .x7 false 8
    · exact grant ⟨false, s.readReg64 .x0 + 8, 8⟩ (by simp [accesses])
    · intro j; exact apart ⟨false, s.readReg64 .x0 + 8, 8⟩ (by simp [accesses]) j.val j.isLt
  · apply load_pair_peer base s a b
    · exact grant ⟨false, s.readReg64 .x0 + 16, 8⟩ (by simp [accesses])
    · exact grant ⟨false, s.readReg64 .x0 + 16 + 8, 8⟩ (by simp [accesses])
    · intro j; exact apart ⟨false, s.readReg64 .x0 + 16, 8⟩ (by simp [accesses]) j.val j.isLt
    · intro j; exact apart ⟨false, s.readReg64 .x0 + 16 + 8, 8⟩ (by simp [accesses]) j.val j.isLt
  · rfl
  · apply zero_peer base s a b
    · exact grant ⟨true, s.readReg64 .x0 + 8, 8⟩ (by simp [accesses])
    · exact grant ⟨true, s.readReg64 .x0 + 8 + 8, 8⟩ (by simp [accesses])
    · intro j; exact (apart ⟨true, s.readReg64 .x0 + 8, 8⟩ (by simp [accesses]) j.val j.isLt).symm
    · intro j; exact (apart ⟨true, s.readReg64 .x0 + 8 + 8, 8⟩ (by simp [accesses]) j.val j.isLt).symm
  · apply word_peer base s a b .xzr 24
    · exact grant ⟨true, s.readReg64 .x0 + 24, 8⟩ (by simp [accesses])
    · intro j; exact (apart ⟨true, s.readReg64 .x0 + 24, 8⟩ (by simp [accesses]) j.val j.isLt).symm
  · rfl
  · rfl
  · change (if s.pstate.z then (patchState s a b).setPC (s.pc + 20) else (patchState s a b).advancePC) =
      patchState (if s.pstate.z then s.setPC (s.pc + 20) else s.advancePC) a b
    split <;> rfl
  · rfl
  · apply byte_peer base s a b .x4
    · exact grant ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses])
    · have h := apart ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses]) 0 (by change 0 < 1; decide)
      exact fun eq => h (by simpa using eq.symm)
  · apply ipv4_peer base s a b
    · exact grant ⟨true, s.readReg64 .x2, 4⟩ (by simp [accesses])
    · intro j; exact (apart ⟨true, s.readReg64 .x2, 4⟩ (by simp [accesses]) j.val j.isLt).symm
  · rfl
  · rfl
  · apply byte_peer base s a b .x4
    · exact grant ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses])
    · have h := apart ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses]) 0 (by change 0 < 1; decide)
      exact fun eq => h (by simpa using eq.symm)
  · apply ipv6_peer base s a b
    · exact grant ⟨true, s.readReg64 .x2, 8⟩ (by simp [accesses])
    · exact grant ⟨true, s.readReg64 .x2 + 8, 8⟩ (by simp [accesses])
    · intro j; exact (apart ⟨true, s.readReg64 .x2, 8⟩ (by simp [accesses]) j.val j.isLt).symm
    · intro j; exact (apart ⟨true, s.readReg64 .x2 + 8, 8⟩ (by simp [accesses]) j.val j.isLt).symm
  · rw [eval_cbz, eval_cbz]
    change (if ((s.readReg64 .x6 == 0) != true) then (patchState s a b).setPC (s.pc + 16)
      else (patchState s a b).advancePC) =
      patchState (if ((s.readReg64 .x6 == 0) != true) then s.setPC (s.pc + 16) else s.advancePC) a b
    split <;> rfl
  · rfl
  · apply byte_peer base s a b .x4
    · exact grant ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses])
    · have h := apart ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses]) 0 (by change 0 < 1; decide)
      exact fun eq => h (by simpa using eq.symm)
  · rfl
  · rfl
  · apply byte_peer base s a b .x4
    · exact grant ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses])
    · have h := apart ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses]) 0 (by change 0 < 1; decide)
      exact fun eq => h (by simpa using eq.symm)
  · rfl
  · apply byte_peer base s a b .x4
    · exact grant ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses])
    · have h := apart ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses]) 0 (by change 0 < 1; decide)
      exact fun eq => h (by simpa using eq.symm)
  · rfl
  · apply byte_peer base s a b .x5
    · exact grant ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses])
    · have h := apart ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses]) 0 (by change 0 < 1; decide)
      exact fun eq => h (by simpa using eq.symm)
  · apply byte_peer base s a b .x7
    · exact grant ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses])
    · have h := apart ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses]) 0 (by change 0 < 1; decide)
      exact fun eq => h (by simpa using eq.symm)
  · change (if s.readReg64 .x6 == 0 then (patchState s a b).setPC (s.pc + 20) else (patchState s a b).advancePC) =
      patchState (if s.readReg64 .x6 == 0 then s.setPC (s.pc + 20) else s.advancePC) a b
    split <;> rfl
  · rfl
  · apply byte_peer base s a b .x4
    · exact grant ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses])
    · have h := apart ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses]) 0 (by change 0 < 1; decide)
      exact fun eq => h (by simpa using eq.symm)
  · rfl
  · apply byte_peer base s a b .x4
    · exact grant ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses])
    · have h := apart ⟨true, s.readReg64 .x2, 1⟩ (by simp [accesses]) 0 (by change 0 < 1; decide)
      exact fun eq => h (by simpa using eq.symm)
  · rfl
  · rfl
  · apply word_peer base s a b .x2 0
    · exact grant ⟨true, s.readReg64 .x0 + 0, 8⟩ (by simp [accesses])
    · intro j; exact (apart ⟨true, s.readReg64 .x0 + 0, 8⟩ (by simp [accesses]) j.val j.isLt).symm
  · rfl
  · rfl

theorem grant_peer (s : State) (inst : Instr) (a : BitVec 64) (b : BitVec 8)
    (site : inst ∈ instructions) (grant : Granted s inst) (apart : AccessApart s inst a) :
    Granted (patchState s a b) inst := by
  intro access member
  rw [access_peer] at member
  unfold Grant
  by_cases write : access.write = true
  · rw [if_pos write]
    exact writable_peer _ _ _ _ _ (by simpa only [Grant, if_pos write] using grant access member)
  · rw [if_neg write]
    have width : access.width = 8 := by
      simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at site
      rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [accesses, List.mem_cons, List.not_mem_nil, or_false] at member
      all_goals rcases member with rfl | rfl <;> first | rfl | exact False.elim (write rfl)
    rw [width]
    exact readable_peer _ _ _ _ (by simpa only [Grant, if_neg write, width] using grant access member)
      (fun i => apart access member i.val (by rw [width]; exact i.isLt))

#print axioms exec_peer
#print axioms grant_peer

end Libp2p.Observed.ARM64
