import Proofs.ShellSockaddrARM64Result

namespace Libp2p.ShellSockaddr.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState write8_allPerm write8_commute write64_commute_patch)

private theorem patchFrame (m : Memory) (a : Addr) (b : BitVec 8) :
    Frame m (m.write8 a b) (fun p => p = a) := by
  have inside : Libp2p.ShellRoom.InBytes a a 1 := ⟨0, by simp⟩
  have frame : Frame m (m.write8 a b) (fun z => Libp2p.ShellRoom.InBytes z a 1) :=
    Frame.write8 inside
  refine ⟨frame.1, fun z apart => frame.2 z ?_⟩
  rintro ⟨i, hit⟩
  have index : i = 0 := by apply Fin.ext; have := i.isLt; omega
  exact apart (by simpa [index] using hit)

private theorem load64_patch (p : Program) (s : State) (a : Addr) (b : BitVec 8)
    (dst : Reg) (off : Addr) (grant : s.mem.canRead (s.readReg64 .x0 + off) 8 = true)
    (apart : ∀ i : Fin 8, s.readReg64 .x0 + off + BitVec.ofNat 64 i.val ≠ a) :
    p.evalInst (.ldr .W64 .X64 false dst (.Offset .x0 off)) (patchState s a b) =
      patchState (p.evalInst (.ldr .W64 .X64 false dst (.Offset .x0 off)) s) a b := by
  have frame := patchFrame s.mem a b
  have pg : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x0 + off) 8 = true :=
    (frame.canRead _ _ apart).trans grant
  rw [load64 p _ dst off pg, load64 p s dst off grant]
  change ((s.setMem (s.mem.write8 a b)).writeReg64 dst ((s.mem.write8 a b).read64 _)).advancePC = _
  rw [show (patchState s a b).readReg64 .x0 = s.readReg64 .x0 from rfl]
  rw [frame.read64 _ apart]
  rfl

private theorem load32_patch (p : Program) (s : State) (a : Addr) (b : BitVec 8)
    (dst : Reg) (off : Addr) (grant : s.mem.canRead (s.readReg64 .x0 + off) 4 = true)
    (apart : ∀ i : Fin 4, s.readReg64 .x0 + off + BitVec.ofNat 64 i.val ≠ a) :
    p.evalInst (.ldr .W32 .W32 false dst (.Offset .x0 off)) (patchState s a b) =
      patchState (p.evalInst (.ldr .W32 .W32 false dst (.Offset .x0 off)) s) a b := by
  have frame := patchFrame s.mem a b
  have pg : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x0 + off) 4 = true :=
    (frame.canRead _ _ apart).trans grant
  rw [load32 p _ dst off pg, load32 p s dst off grant]
  change ((s.setMem (s.mem.write8 a b)).writeReg64 dst (((s.mem.write8 a b).read32 _).setWidth 64)).advancePC = _
  rw [show (patchState s a b).readReg64 .x0 = s.readReg64 .x0 from rfl]
  rw [frame.read32 _ apart]
  rfl

private theorem loadPair_patch (p : Program) (s : State) (a : Addr) (b : BitVec 8)
    (dst other : Reg) (off : Addr)
    (g0 : s.mem.canRead (s.readReg64 .x0 + off) 8 = true)
    (g1 : s.mem.canRead (s.readReg64 .x0 + off + 8) 8 = true)
    (d0 : ∀ i : Fin 8, s.readReg64 .x0 + off + BitVec.ofNat 64 i.val ≠ a)
    (d1 : ∀ i : Fin 8, s.readReg64 .x0 + off + 8 + BitVec.ofNat 64 i.val ≠ a) :
    p.evalInst (.ldp .W64 false dst other (.Offset .x0 off)) (patchState s a b) =
      patchState (p.evalInst (.ldp .W64 false dst other (.Offset .x0 off)) s) a b := by
  have frame := patchFrame s.mem a b
  have pg0 : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x0 + off) 8 = true :=
    (frame.canRead _ _ d0).trans g0
  have pg1 : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x0 + off + 8) 8 = true :=
    (frame.canRead _ _ d1).trans g1
  rw [loadPair p _ dst other off pg0 pg1, loadPair p s dst other off g0 g1]
  change (((s.setMem (s.mem.write8 a b)).writeReg64 dst ((s.mem.write8 a b).read64 _)).writeReg64
    other ((s.mem.write8 a b).read64 _)).advancePC = _
  rw [show (patchState s a b).readReg64 .x0 = s.readReg64 .x0 from rfl]
  rw [frame.read64 _ d0, frame.read64 _ d1]
  rfl

private theorem write16_commute_patch (m : Memory) (p a : BitVec 64) (v : BitVec 16) (b : BitVec 8)
    (apart : ∀ i : Fin 2, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.write8 a b).write16 p v = (m.write16 p v).write8 a b := by
  have h0 := apart 0
  change a ≠ p + 0#64 at h0
  have h1 := apart 1
  change a ≠ p + 1#64 at h1
  simp only [Memory.write16, write8_commute _ a (p + 0#64) b _ h0,
    write8_commute _ a (p + 1#64) b _ h1]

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

private theorem storeWidth_commute (m : Memory) (width : MemWidth) (p a : Addr) (v : Addr) (b : BitVec 8)
    (apart : ∀ i : Fin width.bytes, p + BitVec.ofNat 64 i.val ≠ a) :
    (m.write8 a b).writeSized width p v = (m.writeSized width p v).write8 a b := by
  cases width
  · exact write8_commute m a p b _ (fun same => apart ⟨0, by decide⟩ (by simpa using same.symm))
  · exact write16_commute_patch m p a _ b (fun i same => apart i same.symm)
  · exact write32_commute_patch m p a _ b (fun i same => apart i same.symm)
  · exact write64_commute_patch m p a v b (fun i same => apart i same.symm)

private theorem store_patch (p : Program) (s : State) (a : Addr) (b : BitVec 8)
    (width : MemWidth) (src dst : Reg) (off : Addr) (notSP : dst ≠ .sp)
    (grant : s.mem.canWrite (s.readReg64 dst + off) width.bytes = true)
    (apart : ∀ i : Fin width.bytes, s.readReg64 dst + off + BitVec.ofNat 64 i.val ≠ a) :
    p.evalInst (.str width src (.Offset dst off)) (patchState s a b) =
      patchState (p.evalInst (.str width src (.Offset dst off)) s) a b := by
  have frame := patchFrame s.mem a b
  have pg : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 dst + off) width.bytes = true :=
    (frame.canWrite _ _).trans grant
  rw [store p _ width src dst off notSP pg, store p s width src dst off notSP grant]
  change (s.setMem ((s.mem.write8 a b).writeSized width (s.readReg64 dst + off) (s.readReg64 src))).advancePC = _
  rw [storeWidth_commute _ _ _ _ _ _ apart]
  rfl

private theorem storePair_patch (p : Program) (s : State) (a : Addr) (b : BitVec 8)
    (src other : Reg) (off : Addr)
    (g0 : s.mem.canWrite (s.readReg64 .x1 + off) 8 = true)
    (g1 : s.mem.canWrite (s.readReg64 .x1 + off + 8) 8 = true)
    (d0 : ∀ i : Fin 8, s.readReg64 .x1 + off + BitVec.ofNat 64 i.val ≠ a)
    (d1 : ∀ i : Fin 8, s.readReg64 .x1 + off + 8 + BitVec.ofNat 64 i.val ≠ a) :
    p.evalInst (.stp .W64 src other (.Offset .x1 off)) (patchState s a b) =
      patchState (p.evalInst (.stp .W64 src other (.Offset .x1 off)) s) a b := by
  have frame := patchFrame s.mem a b
  have pg0 : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x1 + off) 8 = true :=
    (frame.canWrite _ _).trans g0
  have pg1 : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x1 + off + 8) 8 = true :=
    (frame.canWrite _ _).trans g1
  rw [storePair p _ src other off pg0 pg1, storePair p s src other off g0 g1]
  change (s.setMem (((s.mem.write8 a b).write64 (s.readReg64 .x1 + off) (s.readReg64 src)).write64
    (s.readReg64 .x1 + off + 8) (s.readReg64 other))).advancePC = _
  rw [write64_commute_patch _ _ _ _ _ (fun i same => d0 i same.symm),
    write64_commute_patch _ _ _ _ _ (fun i same => d1 i same.symm)]
  rfl

set_option maxHeartbeats 2000000 in
private theorem eval_patch (layout : Layout) (p : Program) (s : State)
    (a : Addr) (b : BitVec 8) (inst : Instr)
    (leaf : inst ∈ instructions layout) (grant : accessGranted s inst)
    (apart : ∀ e ∈ (observe s inst).2, ∀ i : Fin e.width, e.address + BitVec.ofNat 64 i.val ≠ a) :
    p.evalInst inst (patchState s a b) = patchState (p.evalInst inst s) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact load64_patch p s a b x9 0
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨false, (s.readReg64 .x0 + 0), 8⟩ (by simp [observe, evalAddrMode]))
  · exact load64_patch p s a b x10 8
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨false, (s.readReg64 .x0 + 8), 8⟩ (by simp [observe, evalAddrMode]))
  · rfl
  · have granted := grant
    simp [accessGranted, observe, evalAddrMode] at granted
    exact storePair_patch p s a b .xzr .xzr 0 (by simpa using granted.1) (by simpa using granted.2)
      (apart ⟨true, (s.readReg64 .x1 + 0), 8⟩ (by simp [observe, evalAddrMode]))
      (apart ⟨true, (s.readReg64 .x1 + 0 + 8), 8⟩ (by simp [observe, evalAddrMode]))
  · have granted := grant
    simp [accessGranted, observe, evalAddrMode] at granted
    exact storePair_patch p s a b .xzr .xzr 16 granted.1 granted.2
      (apart ⟨true, (s.readReg64 .x1 + 16), 8⟩ (by simp [observe, evalAddrMode]))
      (apart ⟨true, (s.readReg64 .x1 + 16 + 8), 8⟩ (by simp [observe, evalAddrMode]))
  · rfl
  · rw [branch, branch]
    change (if s.pstate.z then _ else _) = _
    cases s.pstate.z <;> rfl
  · rfl
  · exact store_patch p s a b .H16 x11 .x1 0 (by decide)
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨true, (s.readReg64 .x1 + 0), 2⟩ (by simp [observe, evalAddrMode]))
  · exact store_patch p s a b .H16 x10 .x1 2 (by decide)
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨true, (s.readReg64 .x1 + 2), 2⟩ (by simp [observe, evalAddrMode]))
  · exact load32_patch p s a b x11 16
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨false, (s.readReg64 .x0 + 16), 4⟩ (by simp [observe, evalAddrMode]))
  · exact store_patch p s a b .W32 x11 .x1 4 (by decide)
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨true, (s.readReg64 .x1 + 4), 4⟩ (by simp [observe, evalAddrMode]))
  · rfl
  · exact store_patch p s a b .X64 x11 .x2 0 (by decide)
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨true, (s.readReg64 .x2 + 0), 8⟩ (by simp [observe, evalAddrMode]))
  · rfl
  · rfl
  · rfl
  · exact store_patch p s a b .H16 x11 .x1 0 (by decide)
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨true, (s.readReg64 .x1 + 0), 2⟩ (by simp [observe, evalAddrMode]))
  · exact store_patch p s a b .H16 x10 .x1 2 (by decide)
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨true, (s.readReg64 .x1 + 2), 2⟩ (by simp [observe, evalAddrMode]))
  · have granted := grant
    simp [accessGranted, observe, evalAddrMode] at granted
    exact loadPair_patch p s a b x11 x12 16 granted.1 granted.2
      (apart ⟨false, (s.readReg64 .x0 + 16), 8⟩ (by simp [observe, evalAddrMode]))
      (apart ⟨false, (s.readReg64 .x0 + 16 + 8), 8⟩ (by simp [observe, evalAddrMode]))
  · have granted := grant
    simp [accessGranted, observe, evalAddrMode] at granted
    exact storePair_patch p s a b x11 x12 8 granted.1 granted.2
      (apart ⟨true, (s.readReg64 .x1 + 8), 8⟩ (by simp [observe, evalAddrMode]))
      (apart ⟨true, (s.readReg64 .x1 + 8 + 8), 8⟩ (by simp [observe, evalAddrMode]))
  · rfl
  · exact store_patch p s a b .X64 x11 .x2 0 (by decide)
      (by simpa [accessGranted, observe, evalAddrMode] using grant)
      (apart ⟨true, (s.readReg64 .x2 + 0), 8⟩ (by simp [observe, evalAddrMode]))
  · rfl
  · rfl

private theorem observation_patch (layout : Layout) (s : State) (a : Addr) (b : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions layout) :
    observe (patchState s a b) inst = observe s inst := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem grant_patch (layout : Layout) (s : State) (a : Addr) (b : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions layout) (grant : accessGranted s inst)
    (apart : ∀ e ∈ (observe s inst).2, ∀ i : Fin e.width, e.address + BitVec.ofNat 64 i.val ≠ a) :
    accessGranted (patchState s a b) inst := by
  unfold accessGranted at grant ⊢
  rw [observation_patch layout s a b inst leaf]
  rw [List.all_eq_true] at grant ⊢
  intro e member
  have frame := patchFrame s.mem a b
  have permitted := grant e member
  cases h : e.write
  · simpa only [h, Bool.false_eq_true, if_false] using
      (frame.canRead e.address e.width (apart e member)).trans
        (by simpa only [h, Bool.false_eq_true, if_false] using permitted)
  · simpa only [h, if_true] using (frame.canWrite e.address e.width).trans
      (by simpa only [h, if_true] using permitted)

private theorem fetch_patch (p : Program) (s : State) (a : BitVec 64) (b : BitVec 8)
    (stable : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a) :
    p.fetchMem (patchState s a b).mem (patchState s a b).pc =
      p.fetchMem s.mem s.pc := by
  have cell (j : Fin 4) : (s.mem.write8 a b).cells (s.pc + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.pc + BitVec.ofNat 64 j.val) := by simp [Memory.write8, stable j]
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (s.mem.write8 a b).cells (s.pc + 0#64) = s.mem.cells (s.pc + 0#64) at h0
  change (s.mem.write8 a b).cells (s.pc + 1#64) = s.mem.cells (s.pc + 1#64) at h1
  change (s.mem.write8 a b).cells (s.pc + 2#64) = s.mem.cells (s.pc + 2#64) at h2
  change (s.mem.write8 a b).cells (s.pc + 3#64) = s.mem.cells (s.pc + 3#64) at h3
  change p.fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, Memory.canExec, write8_allPerm, Memory.read32, Memory.read8,
    h0, h1, h2, h3]

section
attribute [local irreducible] Program.evalInst program

theorem observed_patch {layout : Layout} {base : Addr} {s t : State} {event : Access}
    (step : ObservedStep layout (program layout base) s t event) (a : Addr) (b : BitVec 8)
    (separate : EventSeparate event a) :
    ObservedStep layout (program layout base) (patchState s a b) (patchState t a b) event := by
  cases step with
  | @exec inst running fetched leaf grant =>
    have commuting := eval_patch layout (program layout base) s a b inst leaf grant separate.2
    have seen := observation_patch layout s a b inst leaf
    have allowed := grant_patch layout s a b inst leaf grant separate.2
    rw [← commuting, ← seen]
    have live : (patchState s a b).status = .Running := running
    exact @ObservedStep.exec layout (program layout base) (patchState s a b) inst
      live ((fetch_patch (program layout base) s a b separate.1).trans fetched) leaf allowed

end

end Libp2p.ShellSockaddr.ARM64
