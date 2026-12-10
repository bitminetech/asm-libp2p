import Proofs.ObservedARM64

namespace Libp2p.Observed.ARM64

open Arm64
open Libp2p.VarintPut.ARM64
  (patchState applyStateWrites applyStateWrites_append read64_patch canRead_patch write8_allPerm
    write64_commute_patch write8_commute fetch_patch patch_setPC)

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

def Outside (base : BitVec 64) (size : Nat) (peer : BitVec 64) : Prop :=
  ∀ i < size, base + BitVec.ofNat 64 i ≠ peer

def Peer (base : BitVec 64) (entry : State) (address : BitVec 64) : Prop :=
  (∀ i : Fin image.length, Outside (base + offset i) 4 address) ∧
  Outside (entry.readReg64 .x0) 32 address ∧
  Outside (entry.readReg64 .x1) 8 address ∧
  Outside (entry.readReg64 .x2) 32 address

private theorem scope_apart {entry : State} {base peer : BitVec 64}
    (outside : Peer base entry peer) {s : State} {inst : Instr}
    (scope : ∀ a ∈ accesses s inst, Scope entry a) :
    AccessApart s inst peer := by
  intro access member i hi
  have inside := scope access member
  have away (p : BitVec 64) (n : Nat)
      (outside : Outside p n peer) (within : access.At p n) :
      access.address + BitVec.ofNat 64 i ≠ peer := by
    obtain ⟨off, fit, addr⟩ := within
    have within : off + i < n := by omega
    simpa only [addr, BitVec.ofNat_add, BitVec.add_assoc] using outside (off + i) within
  cases h : access.write
  · rcases (show access.At (entry.readReg64 .x0) 32 ∨ access.At (entry.readReg64 .x1) 8 from
      by simpa [Scope, h] using inside) with input | selector
    · exact away _ _ outside.2.1 input
    · exact away _ _ outside.2.2.1 selector
  · exact away _ _ outside.2.2.2 (by simpa [Scope, h] using inside)

private theorem image_peer {base : BitVec 64} {s entry : State} {a : BitVec 64} (b : BitVec 8)
    (loaded : HasImage base s.mem) (outside : Peer base entry a) :
    HasImage base (patchState s a b).mem := by
  intro i
  obtain ⟨align, exec, word⟩ := loaded i
  let p := base + offset i
  have h0 : p ≠ a := by simpa [p] using outside.1 i 0 (by decide)
  have h1 : p + 1#64 ≠ a := outside.1 i 1 (by decide)
  have h2 : p + 2#64 ≠ a := outside.1 i 2 (by decide)
  have h3 : p + 3#64 ≠ a := outside.1 i 3 (by decide)
  refine ⟨align, ?_, ?_⟩
  · change (s.mem.write8 a b).canExec p 4 = true
    simpa only [Memory.canExec, write8_allPerm] using exec
  · have c0 : (s.mem.write8 a b).cells (p + 0#64) = s.mem.cells (p + 0#64) := by
      simp [Memory.write8, h0]
    have c1 : (s.mem.write8 a b).cells (p + 1#64) = s.mem.cells (p + 1#64) := by
      simp [Memory.write8, h1]
    have c2 : (s.mem.write8 a b).cells (p + 2#64) = s.mem.cells (p + 2#64) := by
      simp [Memory.write8, h2]
    have c3 : (s.mem.write8 a b).cells (p + 3#64) = s.mem.cells (p + 3#64) := by
      simp [Memory.write8, h3]
    have same : (s.mem.write8 a b).read32 p = s.mem.read32 p := by
      simp only [Memory.read32, Memory.read8, c0, c1, c2, c3]
    exact same.trans word

theorem FetchTrace.patch {base a : BitVec 64} {entry initial final : State}
    {sites : List Nat} (trace : FetchTrace base (Scope entry) sites initial final)
    (b : BitVec 8) (outside : Peer base entry a) :
    FetchTrace base (Scope entry) sites (patchState initial a b) (patchState final a b) := by
  induction trace with
  | done s image => exact .done _ (image_peer b image outside)
  | @next i rest s final within running pc loaded footprint tail ih =>
    have inInstructions : i < instructions.length := within
    have site : instructions[i]! ∈ instructions := by
      rw [getElem!_pos instructions i inInstructions]
      exact List.getElem_mem _
    have grant : Granted s instructions[i]! := fun access member => (footprint access member).1
    have apart : AccessApart s instructions[i]! a :=
      scope_apart outside (fun access member => (footprint access member).2)
    have commute := exec_peer base s instructions[i]! a b site grant apart
    refine .next within running pc (image_peer b loaded outside) ?_ ?_
    · intro access member
      have original := member
      rw [access_peer] at original
      exact ⟨grant_peer s instructions[i]! a b site grant apart access member,
        (footprint access original).2⟩
    · rw [commute]
      exact ih

abbrev Writes := List (BitVec 64 × BitVec 8)

theorem FetchTrace.patches {base : BitVec 64} {entry initial final : State}
    {sites : List Nat} (trace : FetchTrace base (Scope entry) sites initial final)
    (writes : Writes) (outside : ∀ w ∈ writes, Peer base entry w.1) :
    FetchTrace base (Scope entry) sites
      (applyStateWrites initial writes) (applyStateWrites final writes) := by
  induction writes generalizing initial final with
  | nil => exact trace
  | cons w tail ih =>
    exact ih (trace.patch w.2 (outside w (by simp)))
      (fun z hz => outside z (by simp [hz]))

private theorem writes_preserve {α : Type} (observe : State → α)
    (one : ∀ s a b, observe (patchState s a b) = observe s)
    (s : State) (writes : Writes) : observe (applyStateWrites s writes) = observe s := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact (ih (patchState s w.1 w.2)).trans (one s w.1 w.2)

private theorem writes_pc (s : State) (writes : Writes) :
    (applyStateWrites s writes).pc = s.pc :=
  writes_preserve State.pc (by intros; rfl) s writes

private theorem writes_read8 (s : State) (writes : Writes) (address : BitVec 64)
    (apart : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.read8 address = s.mem.read8 address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.read8 address = s.mem.read8 address
    rw [ih (patchState s w.1 w.2) (by intro v hv; exact apart v (by simp [hv]))]
    simp [patchState, State.setMem, Memory.read8, Memory.write8, apart w (by simp)]

private theorem readBytes_agree (m n : Memory) (p : BitVec 64) (size : Nat)
    (agrees : ∀ i < size, m.read8 (p + BitVec.ofNat 64 i) = n.read8 (p + BitVec.ofNat 64 i)) :
    m.readBytes p size = n.readBytes p size := by
  induction size generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold Memory.readBytes
    congr 1
    · simpa using agrees 0 (by omega)
    · apply ih
      intro i bound
      simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1] using agrees (1 + i) (by omega)

/-- Each peer slot takes effect before its fetched instruction. Return ends the schedule. -/
inductive Interleaves (base : BitVec 64) (stop : BitVec 64) :
    List Nat → List Writes → State → State → Prop
  | done (s : State) (returned : s.pc = stop) : Interleaves base stop [] [] s s
  | next {i : Nat} {sites : List Nat} {slots : List Writes} {initial after final : State}
      (writes : Writes) (pending : initial.pc ≠ stop)
      (cpu : Step (program base) (applyStateWrites initial writes) after)
      (rest : Interleaves base stop sites slots after final) :
      Interleaves base stop (i :: sites) (writes :: slots) initial final

theorem FetchTrace.schedule {base stop : BitVec 64} {entry initial final : State}
    {sites : List Nat} (trace : FetchTrace base (Scope entry) sites initial final)
    (returned : final.pc = stop) (outsideReturn : ∀ i : Fin image.length, base + offset i ≠ stop)
    (slots : List Writes) (count : slots.length = sites.length)
    (allowed : ∀ w ∈ slots.flatten, Peer base entry w.1) :
    Interleaves base stop sites slots initial (applyStateWrites final slots.flatten) := by
  induction sites generalizing initial final slots with
  | nil =>
    cases trace
    cases slots with
    | nil => exact .done _ returned
    | cons => simp at count
  | cons i is ih =>
    cases slots with
    | nil => simp at count
    | cons front tail =>
      have frontAllowed : ∀ w ∈ front, Peer base entry w.1 :=
        fun w member => allowed w (by simp [member])
      have tailAllowed : ∀ w ∈ tail.flatten, Peer base entry w.1 :=
        fun w member => allowed w (by simp [member])
      have patched := trace.patches front frontAllowed
      cases patched with
      | next within running pc loaded footprint remaining =>
        have beforeReturn : initial.pc ≠ stop := by
          rw [← writes_pc initial front, pc]
          exact outsideReturn ⟨i, within⟩
        have step : Step (program base) (applyStateWrites initial front)
            ((program base).evalInst instructions[i]! (applyStateWrites initial front)) := by
          apply Step.exec running
          rw [pc]
          simpa only [getElem!_pos instructions i (show i < instructions.length from within)] using
            fetch_instruction loaded ⟨i, within⟩
        have following := ih remaining
          ((writes_pc final front).trans returned)
          tail (by simpa using count) tailAllowed
        simpa only [List.flatten_cons, applyStateWrites_append] using
          (Interleaves.next front beforeReturn step following :
            Interleaves base stop (i :: is) (front :: tail) initial _)

theorem scheduled_baseline (base : BitVec 64) (s : State) (read : Readable s)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (write : Writable s)
    (returnSeparate : ∀ i : Fin image.length, base + offset i ≠ s.readReg64 .lr)
    (slots : List Writes) (count : slots.length = (path (ipv6 s) (quic s)).length)
    (allowed : ∀ w ∈ slots.flatten, Peer base s w.1) :
    ∃ serial final,
      FetchTrace base (Scope s) (path (ipv6 s) (quic s)) s serial ∧
      Interleaves base (s.readReg64 .lr) (path (ipv6 s) (quic s)) slots s final ∧
      final = applyStateWrites serial slots.flatten ∧
      final.pc = s.readReg64 .lr ∧ final.status = .Running ∧ final.sp = s.sp ∧
      final.readReg64 .x0 = 0 ∧
      (final.mem.readBytes (s.readReg64 .x2) 32).map BitVec.toNat = referenceOutput s := by
  obtain ⟨serial, _, pc, status, sp, result, output, _, _, _, sites, _, pathEq, trace⟩ :=
    baseline base s read loaded running entry write returnSeparate
  subst sites
  let final := applyStateWrites serial slots.flatten
  refine ⟨serial, final, trace, trace.schedule pc returnSeparate slots count allowed, rfl,
    (writes_pc ..).trans pc,
    (writes_preserve State.status (by intros; rfl) ..).trans status,
    (writes_preserve State.sp (by intros; rfl) ..).trans sp,
    (writes_preserve (fun state => state.readReg64 .x0) (by intros; rfl) ..).trans result, ?_⟩
  have unchanged (offset : Nat) (bound : offset < 32) :
      final.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 offset) =
        serial.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 offset) :=
    writes_read8 serial slots.flatten _ fun w member => (allowed w member).2.2.2 offset bound
  rw [← output]
  apply congrArg (List.map BitVec.toNat)
  exact readBytes_agree _ _ _ _ unchanged

#print axioms scheduled_baseline

end Libp2p.Observed.ARM64
