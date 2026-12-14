import Proofs.GossipInReadyX86_64Calls
import Proofs.QCloseX86_64Steps

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64 (spill call_effect)
open MplexHeader.X86_64.Memory (Agree)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def localStack (s : Cpu) : Addr := s.regs.rsp - 40

theorem local_slot (s : Cpu) (i : Nat) :
    localStack s + BitVec.ofNat 64 (8 * i) = slot s (1 + i) := by
  simpa [localStack, slot, frame, QClose.X86_64.frame, QClose.X86_64.privateStack, Nat.mul_add]
    using QClose.X86_64.frame_offset s (8*i)

theorem nested_slot (s : Cpu) : localStack s - 8#64 = slot s 0 := by
  unfold localStack slot frame
  rw [BitVec.sub_sub]
  change s.regs.rsp - 48#64 = s.regs.rsp - 48#64 + 0#64
  rw [BitVec.add_zero]

theorem slot_frame (s : Cpu) (i : Nat) (fits : 8 * i + 8 ≤ 56) :
    ∀ {a}, Span (slot s i) 8 a → Span (frame s) 56 a :=
  fun h => subspan fits h

theorem image_agree {base : Addr} {m n : Mem} (agreement : Agree m n base image.length)
    (loaded : HasImage base n) : HasImage base m := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i inside
  rw [agreement _ ⟨i, List.mem_range.mp inside, rfl⟩]


theorem atSite {rights : Rights} {base : Addr} {s t : Cpu} {event : Event}
    (i : Fin 21) (exec : ∀ a, Span base image.length a → rights.execute a 1)
    (loaded : HasImage base s.mem) (running : s.ms = none)
    (pc : s.rip = site base i.val)
    (effect : step instructions[i.val]! s = t)
    (access : observation s instructions[i.val]! = event) (permission : grant rights event) :
    Step rights base s t event := by
  subst t
  rw [← access] at permission ⊢
  refine .wrapper i running pc (fetch_site base s i loaded pc) permission ?_
  intro j
  have covers : ∀ i : Fin 21, offsets[i.val]! + instructions[i.val]!.len ≤ image.length := by
    decide +kernel
  apply exec
  refine ⟨offsets[i.val]! + j.val, by have := covers i; have := j.isLt; omega, ?_⟩
  rw [pc, site, BitVec.ofNat_add, BitVec.add_assoc]

private theorem lea_slot (s : Cpu) (live : s.ms = none) (off : Addr) :
    let t := step ⟨.lea .q .rdx {base := some .rsp, disp := off}, 5⟩ s
    t.regs = s.regs.set .rdx (s.regs.rsp + off) ∧ t.mem = s.mem ∧
    t.rip = s.rip + 5#64 ∧ t.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

theorem prefix_run {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) :
    ∃ t, Retires rights base ((List.range 5).map (wrapperAccess base s)) s t ∧
      t.rip = streamEntry base ∧ t.ms = none ∧ t.regs.rsp = slot s 0 ∧
      t.regs.rdi = stateAddr s ∧ t.regs.rsi = queryAddr s ∧ t.regs.rdx = slot s 3 ∧
      t.mem = streamSetupMemory base s := by
  generalize r0 : step instructions[0]! s = a
  have h0 : a.regs = {s.regs with rsp := localStack s} ∧
      a.mem = s.mem ∧ a.rip = s.rip + 4 ∧ a.ms = none := by
    rw [← r0]
    exact QClose.X86_64.subtract s e.running
  generalize r1 : step instructions[1]! a = b
  have h1 : b.mem = a.mem.writeSize .q (slot s 1) (stateAddr s) ∧ b.regs = a.regs ∧
      b.rip = a.rip + 4 ∧ b.ms = none := by
    rw [← r1]
    have h := spill a h0.2.2.2 .rdi 0 4
    simpa [h0.1, Regs.get, stateAddr, ← local_slot s 0] using h
  generalize r2 : step instructions[2]! b = c
  have h2 : c.mem = b.mem.writeSize .q (slot s 2) (queryAddr s) ∧ c.regs = b.regs ∧
      c.rip = b.rip + 5 ∧ c.ms = none := by
    rw [← r2]
    have h := spill b h1.2.2.2 .rsi 8 5
    simpa [h1.2.1, h0.1, Regs.get, queryAddr, ← local_slot s 1] using h
  generalize r3 : step instructions[3]! c = f
  have h3 : f.regs = c.regs.set .rdx (slot s 3) ∧ f.mem = c.mem ∧
      f.rip = c.rip + 5 ∧ f.ms = none := by
    rw [← r3]
    have h := lea_slot c h2.2.2.2 16
    simpa [h2.2.1, h1.2.1, h0.1, ← local_slot s 2] using h
  have resume : f.rip + 5#64 = streamResume base := by
    rw [h3.2.2.1, h2.2.2.1, h1.2.2.1, h0.2.2.1, e.pc]
    simp [BitVec.add_assoc, streamResume]
  have stack : f.regs.rsp - 8#64 = slot s 0 := by
    rw [h3.1, h2.2.1, h1.2.1, h0.1]
    exact nested_slot s
  have target : canonical (f.rip + 5#64 + (-24231#64)) = true := by
    rw [resume, stream_target]
    exact e.streamCanonical
  generalize r4 : step instructions[4]! f = t
  have h4 : t.rip = streamEntry base ∧
      t.regs = {f.regs with rsp := slot s 0} ∧
      t.mem = f.mem.writeSize .q (slot s 0) (streamResume base) ∧ t.ms = none := by
    rw [← r4]
    have h := call_effect f h3.2.2.2 (-24231#64) target
    simpa only [resume, stack, stream_target] using h
  have code (p : Addr) (inside : Span base image.length p) : rights.execute p 1 :=
    e.executable p (.inl inside)
  have separate (i : Fin 6) : Disjoint base image.length (slot s i.val) 8 :=
    fun p pc slotByte => e.frameImage p
      (slot_frame s _ (by have := i.isLt; omega) slotByte) pc
  have ai : HasImage base a.mem := h0.2.1 ▸ e.wrapperImage
  have bi : Agree b.mem s.mem base image.length := by
    rw [h1.1, h0.2.1]
    exact (show Agree s.mem s.mem base image.length from fun _ _ => rfl).writeWord (separate 1)
  have ci : Agree c.mem s.mem base image.length := by rw [h2.1]; exact bi.writeWord (separate 2)
  have fi : Agree f.mem s.mem base image.length := by rwa [h3.2.1]
  have p0 : s.rip = site base 0 := by simp [site, e.pc, offsets]
  have p1 : a.rip = site base 1 := by rw [h0.2.2.1, e.pc]; rfl
  have p2 : b.rip = site base 2 := by rw [h1.2.2.1, h0.2.2.1, e.pc]; simp [site, offsets, BitVec.add_assoc]
  have p3 : c.rip = site base 3 := by rw [h2.2.2.1, h1.2.2.1, h0.2.2.1, e.pc]; simp [site, offsets, BitVec.add_assoc]
  have p4 : f.rip = site base 4 := by
    rw [h3.2.2.1, h2.2.2.1, h1.2.2.1, h0.2.2.1, e.pc]
    simp [site, offsets, BitVec.add_assoc]
  have onlyWrite (i : Fin 6) (pc : Addr) : grant rights (pc, [(true, slot s i.val, 8)]) := by
    intro w p n member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl,rfl⟩
    exact e.stackWritable i
  have noData (pc : Addr) : grant rights (pc, []) := fun _ _ _ h => (List.not_mem_nil h).elim
  have step0 : Step rights base s a (wrapperAccess base s 0) :=
    atSite 0 code e.wrapperImage e.running p0 r0 (by change (s.rip, []) = _; rw [p0]; rfl)
      (noData _)
  have step1 : Step rights base a b (wrapperAccess base s 1) := by
    apply atSite 1 code ai h0.2.2.2 p1 r1 _ (onlyWrite 1 _)
    change (a.rip, [(true, a.regs.rsp + 0#64 + 0#64, 8)]) =
      (site base 1, [(true, slot s 1, 8)])
    have actual : a.regs.rsp = localStack s := by rw [h0.1]
    have loc : localStack s + 0#64 = slot s 1 := local_slot s 0
    rw [p1, actual, BitVec.add_zero, loc]
  have step2 : Step rights base b c (wrapperAccess base s 2) := by
    apply atSite 2 code (image_agree bi e.wrapperImage) h1.2.2.2 p2 r2 _ (onlyWrite 2 _)
    change (b.rip, [(true, b.regs.rsp + 0#64 + 8#64, 8)]) =
      (site base 2, [(true, slot s 2, 8)])
    have actual : b.regs.rsp = localStack s := by rw [h1.2.1, h0.1]
    have loc : localStack s + 8#64 = slot s 2 := local_slot s 1
    rw [p2, actual, BitVec.add_zero, loc]
  have step3 : Step rights base c f (wrapperAccess base s 3) :=
    atSite 3 code (image_agree ci e.wrapperImage) h2.2.2.2 p3 r3
      (by change (c.rip, []) = _; rw [p3]; rfl) (noData _)
  have step4 : Step rights base f t (wrapperAccess base s 4) :=
    atSite 4 code (image_agree fi e.wrapperImage) h3.2.2.2 p4 r4
      (by change (f.rip, [(true, f.regs.rsp - 8#64, 8)]) = _; rw [p4, stack]; rfl)
      (onlyWrite 0 _)
  refine ⟨t, .next step0 (.next step1 (.next step2 (.next step3 (.next step4 (.done _))))),
    h4.1, h4.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h4.2.1]
  · rw [h4.2.1, h3.1, h2.2.1, h1.2.1, h0.1]
    rfl
  · rw [h4.2.1, h3.1, h2.2.1, h1.2.1, h0.1]
    rfl
  · rw [h4.2.1, h3.1]
    rfl
  · rw [h4.2.2.1, h3.2.1, h2.1, h1.1, h0.2.1]
    rfl

end Libp2p.GossipInReady.X86_64
