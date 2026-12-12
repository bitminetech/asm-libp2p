import Proofs.DecayX86_64Values
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.Decay.X86_64

open X86 X86.SoftFloat

def product (s : Cpu) : Word := x86Product (counter s) (factor s)
def multiplicationFlags (s : Cpu) : BitVec 32 := (fmul binary64 0 (counter s) (factor s)).2
def comparisonFlags (s : Cpu) : BitVec 32 := preFlags binary64 false (threshold s) (binary64.mag (product s))

private theorem observeAt (base : Val) (s t : Cpu) (event : Event) (i : Fin 14)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (floating : i.val = 2 ∨ i.val = 8 → (s.mxcsr >>> (7 : Nat)) &&& 63 = 63)
    (branching : i.val = 9 → X86.canonical (s.rip + 2 + 4) = true)
    (returning : i.val = 13 → X86.canonical (s.mem.readSize .q s.regs.rsp) = true)
    (state : effect i s = t) (observation : observe s instructions[i.val] = event) :
    ObservedStep base s t event := by
  have fetched := fetch_site base s i.val i.isLt loaded pc
  rw [getElem!_pos instructions i.val i.isLt] at fetched
  rw [← observation, ← state, ← instruction_effect i s running floating branching returning]
  exact .exec running fetched

private theorem append {base : Val} {s t u : Cpu} {before after : List Event}
    (first : Retires base before s t) (second : Retires base after t u) :
    Retires base (before ++ after) s u := by
  induction first with
  | done => exact second
  | next h _ ih => exact .next h (ih second)

private theorem xmm_preserved (s : Cpu) (r w : XmmReg) (value : BitVec 128) (keep : r ≠ w) :
    (s.setXmm w value).getXmm r = s.getXmm r := by
  cases r <;> cases w <;> first | rfl | contradiction

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
private theorem first_prefix (base : Val) (s : Cpu) (e : Entry base s) :
    ∃ t, Retires base ([0, 1, 2, 3].map (eventAt base s)) s t ∧
      t.rip = base + 16 ∧ t.mem = s.mem ∧ t.ms = s.ms ∧ t.regs = s.regs ∧
      low t .x1 = product s ∧ low t .x2 = threshold s ∧ fpEnvironment t ∧
      t.mxcsr = s.mxcsr ||| multiplicationFlags s ∧
      (∀ r : XmmReg, r ∉ [.x0, .x1, .x2] → t.getXmm r = s.getXmm r) := by
  let a0 := s
  let a1 := effect 0 a0
  let a2 := effect 1 a1
  let a3 := effect 2 a2
  let a4 := effect 3 a3
  have pc0 : a0.rip = base + 0#64 := by rw [BitVec.add_zero]; exact e.pc
  have pc1 : a1.rip = base + 4 := by change a0.rip + 4 = _; rw [pc0, BitVec.add_zero]
  have pc2 : a2.rip = base + 8 := by change a1.rip + 4 = _; rw [pc1, BitVec.add_assoc]; rfl
  have pc3 : a3.rip = base + 12 := by change a2.rip + 4 = _; rw [pc2, BitVec.add_assoc]; rfl
  have pc4 : a4.rip = base + 16 := by change a3.rip + 4 = _; rw [pc3, BitVec.add_assoc]; rfl
  have env2 : fpEnvironment a2 := e.floating
  have env4 : fpEnvironment a4 := mul_environment a2 env2
  have in1 : low a2 .x1 = counter s := low_set s .x1 (counter s)
  have in0 : low a2 .x0 = factor s := low_set a1 .x0 (factor s)
  obtain ⟨value, flags⟩ := multiplication a2 (rounding_mode a2 env2)
  rw [in1, in0] at value flags
  have unchangedLane (t : Cpu) : low (effect 3 t) .x1 = low t .x1 := by
    change ((t.setXmm .x2 ((threshold t).setWidth 128)).getXmm .x1).setWidth 64 = _
    rw [xmm_preserved _ _ _ _ (by decide)]
    rfl
  have out1 : low a4 .x1 = product s := (unchangedLane a3).trans value
  have out2 : low a4 .x2 = threshold s := low_set a3 .x2 (threshold s)
  let site := eventAt base s
  have o0 : ObservedStep base a0 a1 (site 0) := by
    apply observeAt base a0 a1 (site 0) 0 e.loaded e.running pc0
    · omega
    · omega
    · omega
    · rfl
    · change (a0.rip, some (false, (a0.regs.rdi + 0#64) + 0#64, 8)) =
        (base + 0#64, some (false, s.regs.rdi, 8))
      simp only [pc0, BitVec.add_zero]
      rfl
  have o1 : ObservedStep base a1 a2 (site 1) := by
    apply observeAt base a1 a2 (site 1) 1 e.loaded e.running pc1
    · omega
    · omega
    · omega
    · rfl
    · change (a1.rip, some (false, (a1.regs.rsi + 0#64) + 0#64, 8)) =
        (base + 4#64, some (false, s.regs.rsi, 8))
      rw [pc1, BitVec.add_zero, BitVec.add_zero]
      rfl
  have o2 : ObservedStep base a2 a3 (site 2) := by
    apply observeAt base a2 a3 (site 2) 2 e.loaded e.running pc2
    · intro _; exact mask_bits a2 env2
    · omega
    · omega
    · rfl
    · change (a2.rip, none) = (base + 8#64, none)
      rw [pc2]
      rfl
  have o3 : ObservedStep base a3 a4 (site 3) := by
    apply observeAt base a3 a4 (site 3) 3 e.loaded e.running pc3
    · omega
    · omega
    · omega
    · rfl
    · change (a3.rip, some (false, (a3.regs.rdx + 0#64) + 0#64, 8)) =
        (base + 12#64, some (false, s.regs.rdx, 8))
      rw [pc3, BitVec.add_zero, BitVec.add_zero]
      rfl
  refine ⟨a4, .next o0 (.next o1 (.next o2 (.next o3 (.done _)))), pc4, rfl, rfl, rfl, out1, out2,
    env4, flags, ?_⟩
  intro r keep
  cases r <;> first | rfl | simp at keep

private def GprsKept (s t : Cpu) : Prop :=
  ∀ r : GPR, r ∉ [.rax, .rcx, .rsp] → t.regs.get r = s.regs.get r

private def XmmKept (s t : Cpu) : Prop :=
  ∀ r : XmmReg, r ∉ [.x0, .x1, .x2, .x3] → t.getXmm r = s.getXmm r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem middle_prefix (base : Val) (s t : Cpu) (entry : Entry base s)
    (pc : t.rip = base + 16#64) (memory : t.mem = s.mem) (running : t.ms = s.ms)
    (regs : t.regs = s.regs) (p : low t .x1 = product s) (cutoff : low t .x2 = threshold s)
    (env : fpEnvironment t) :
    ∃ u, Retires base ([4, 5, 6, 7, 8].map (eventAt base s)) t u ∧
      u.rip = base + 43#64 ∧ u.mem = s.mem ∧ u.ms = s.ms ∧
      GprsKept t u ∧ u.regs.rsp = s.regs.rsp ∧ low u .x1 = product s ∧
      (u.flags.cf || u.flags.zf) = !below (product s) (threshold s) ∧
      u.mxcsr = t.mxcsr ||| comparisonFlags s ∧ XmmKept t u := by
  let a4 := t
  let a5 := effect 4 a4
  let a6 := effect 5 a5
  let a7 := effect 6 a6
  let a8 := effect 7 a7
  let a9 := effect 8 a8
  let site := eventAt base s
  have pc4 : a4.rip = base + 16#64 := pc
  have pc5 : a5.rip = base + 21#64 := by change a4.rip + 5#64 = _; rw [pc4, BitVec.add_assoc]; rfl
  have pc6 : a6.rip = base + 31#64 := by change a5.rip + 10#64 = _; rw [pc5, BitVec.add_assoc]; rfl
  have pc7 : a7.rip = base + 34#64 := by change a6.rip + 3#64 = _; rw [pc6, BitVec.add_assoc]; rfl
  have pc8 : a8.rip = base + 39#64 := by change a7.rip + 5#64 = _; rw [pc7, BitVec.add_assoc]; rfl
  have pc9 : a9.rip = base + 43#64 := by change a8.rip + 4#64 = _; rw [pc8, BitVec.add_assoc]; rfl
  have loaded : ImageLoaded base t.mem := by rw [memory]; exact entry.loaded
  have active : t.ms = none := running.trans entry.running
  have env8 : fpEnvironment a8 := env
  have absWord : a7.regs.rcx = binary64.mag (product s) := by
    change low a4 .x1 &&& 0x7fffffffffffffff = _
    rw [p, binary64_unsigned]
  have b : low a8 .x3 = binary64.mag (product s) :=
    (low_set a7 .x3 a7.regs.rcx).trans absWord
  have preservedLane (v : Cpu) (r : XmmReg) (hr : r ≠ .x3) :
      low (effect 7 v) r = low v r := by
    change ((v.setXmm .x3 _).getXmm r).setWidth 64 = _
    rw [xmm_preserved _ _ _ _ hr]
    rfl
  have a : low a8 .x2 = threshold s :=
    (preservedLane a7 .x2 (by decide)).trans cutoff
  have switch := compare_flags a8 (product s) (threshold s) a b
  have flags : a9.mxcsr = t.mxcsr ||| comparisonFlags s := by
    change t.mxcsr ||| preFlags binary64 false (low a8 .x2) (low a8 .x3) = _
    rw [a, b]
    rfl
  have o4 : ObservedStep base a4 a5 (site 4) := by
    apply observeAt base a4 a5 (site 4) 4 loaded active pc4
    · omega
    · omega
    · omega
    · rfl
    · change (a4.rip, none) = (base + 16#64, none)
      rw [pc4]
  have o5 : ObservedStep base a5 a6 (site 5) := by
    apply observeAt base a5 a6 (site 5) 5 loaded active pc5
    · omega
    · omega
    · omega
    · rfl
    · change (a5.rip, none) = (base + 21#64, none)
      rw [pc5]
  have o6 : ObservedStep base a6 a7 (site 6) := by
    apply observeAt base a6 a7 (site 6) 6 loaded active pc6
    · omega
    · omega
    · omega
    · rfl
    · change (a6.rip, none) = (base + 31#64, none)
      rw [pc6]
  have o7 : ObservedStep base a7 a8 (site 7) := by
    apply observeAt base a7 a8 (site 7) 7 loaded active pc7
    · omega
    · omega
    · omega
    · rfl
    · change (a7.rip, none) = (base + 34#64, none)
      rw [pc7]
  have o8 : ObservedStep base a8 a9 (site 8) := by
    apply observeAt base a8 a9 (site 8) 8 loaded active pc8
    · intro _; exact mask_bits a8 env8
    · omega
    · omega
    · rfl
    · change (a8.rip, none) = (base + 39#64, none)
      rw [pc8]
  refine ⟨a9, .next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.done _))))), pc9,
    memory, running, ?_, ?_, (preservedLane a7 .x1 (by decide)).trans p, switch, flags, ?_⟩
  · intro r keep
    cases r <;> first | rfl | simp at keep
  · change t.regs.rsp = s.regs.rsp
    exact congrArg Regs.rsp regs
  · intro r keep
    have neq : r ≠ .x3 := fun h => keep (by simp [h])
    change (a7.setXmm .x3 _).getXmm r = _
    rw [xmm_preserved _ _ _ _ neq]
    rfl

private theorem choose_output (base : Val) (s t : Cpu) (entry : Entry base s)
    (pc : t.rip = base + 43#64) (memory : t.mem = s.mem) (running : t.ms = s.ms)
    (p : low t .x1 = product s)
    (decision : (t.flags.cf || t.flags.zf) = !below (product s) (threshold s)) :
    ∃ u, Retires base ((9 :: if below (product s) (threshold s) then [10] else []).map (eventAt base s)) t u ∧
      u.rip = base + 49#64 ∧ u.mem = t.mem ∧ u.ms = t.ms ∧ u.regs = t.regs ∧
      low u .x1 = output s ∧ u.mxcsr = t.mxcsr ∧ XmmKept t u := by
  let site := eventAt base s
  let a10 := t.setRip (t.rip + 2#64)
  let a11 := effect 10 a10
  let jumped := t.setRip (t.rip + 2#64 + 4#64)
  have loaded : ImageLoaded base t.mem := by rw [memory]; exact entry.loaded
  have active : t.ms = none := running.trans entry.running
  have canonical : X86.canonical (t.rip + 2#64 + 4#64) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact entry.storePcCanonical
  have o9 : ObservedStep base t (effect 9 t) (site 9) := by
    apply observeAt base t (effect 9 t) (site 9) 9 loaded active pc
    · omega
    · exact fun _ => canonical
    · omega
    · rfl
    · change (t.rip, none) = (base + 43#64, none)
      rw [pc]
  have pc10 : a10.rip = base + 45#64 := by
    change t.rip + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have o10 : ObservedStep base a10 a11 (site 10) := by
    apply observeAt base a10 a11 (site 10) 10 loaded active pc10
    · omega
    · omega
    · omega
    · rfl
    · change (a10.rip, none) = (base + 45#64, none)
      rw [pc10]
  have productOutput : output s =
      if below (product s) (threshold s) then 0 else product s := rfl
  by_cases selected : below (product s) (threshold s) = true
  · have useZero : effect 9 t = a10 := by
      change t.setRip (if t.flags.cf || t.flags.zf then _ else _) = _
      rw [decision, selected]
      rfl
    rw [useZero] at o9
    simp only [if_pos selected]
    refine ⟨a11, .next o9 (.next o10 (.done _)), ?_, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · change a10.rip + 4#64 = _
      rw [pc10, BitVec.add_assoc]
      rfl
    · rw [productOutput, if_pos selected]
      exact low_set a10 .x1 0
    · intro r keep
      have neq : r ≠ .x1 := fun h => keep (by simp [h])
      change (a10.setXmm .x1 0).getXmm r = _
      exact xmm_preserved a10 r .x1 0 neq
  · have useProduct : effect 9 t = jumped := by
      have no : below (product s) (threshold s) = false := Bool.eq_false_iff.mpr selected
      change t.setRip (if t.flags.cf || t.flags.zf then _ else _) = _
      rw [decision, no]
      rfl
    rw [useProduct] at o9
    simp only [if_neg selected]
    refine ⟨jumped, .next o9 (.done _), ?_, rfl, rfl, rfl, ?_, rfl, fun _ _ => rfl⟩
    · change t.rip + 2#64 + 4#64 = _
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · rw [productOutput, if_neg selected]
      exact p

private theorem writeLeavesImage (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rdi v) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [Mem.writeSize, Size.bytes, VarintLength.X86_64.writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.codeSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem writeLeavesReturn (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    (s.mem.writeSize .q s.regs.rdi v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply VarintLength.X86_64.may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, VarintLength.X86_64.writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact (entry.counterSeparate ⟨j, jInside⟩ ⟨i, inside⟩).2.2 hit.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem store_suffix (base : Val) (s t : Cpu) (entry : Entry base s)
    (pc : t.rip = base + 49#64) (mem : t.mem = s.mem) (running : t.ms = s.ms)
    (dst : t.regs.rdi = s.regs.rdi) (stack : t.regs.rsp = s.regs.rsp)
    (value : low t .x1 = output s) :
    ∃ u, Retires base ([11, 12, 13].map (eventAt base s)) t u ∧
      u.rip = s.mem.readSize .q s.regs.rsp ∧ u.mem = s.mem.writeSize .q s.regs.rdi (output s) ∧
      u.regs.rax = 0 ∧ u.regs.rsp = s.regs.rsp + 8 ∧ u.ms = s.ms ∧ GprsKept t u ∧
      u.mxcsr = t.mxcsr ∧ XmmKept t u := by
  let a11 := t
  let a12 := effect 11 a11
  let a13 := effect 12 a12
  let a14 := effect 13 a13
  let site := eventAt base s
  have pc11 : a11.rip = base + 49#64 := pc
  have pc12 : a12.rip = base + 53#64 := by change a11.rip + 4#64 = _; rw [pc11, BitVec.add_assoc]; rfl
  have pc13 : a13.rip = base + 55#64 := by change a12.rip + 2#64 = _; rw [pc12, BitVec.add_assoc]; rfl
  have loaded : ImageLoaded base t.mem := by rw [mem]; exact entry.loaded
  have active : t.ms = none := running.trans entry.running
  have stored : a12.mem = s.mem.writeSize .q s.regs.rdi (output s) := by
    change t.mem.writeSize .q t.regs.rdi (low t .x1) = _
    rw [mem, dst, value]
  have loadedNext : ImageLoaded base a12.mem := by rw [stored]; exact writeLeavesImage base s entry _
  have returned : a13.mem.readSize .q a13.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a12.mem.readSize .q t.regs.rsp = _
    rw [stored, stack, writeLeavesReturn base s entry]
  have o11 : ObservedStep base a11 a12 (site 11) := by
    apply observeAt base a11 a12 (site 11) 11 loaded active pc11
    · omega
    · omega
    · omega
    · rfl
    · change (a11.rip, some (true, (t.regs.rdi + 0#64) + 0#64, 8)) =
        (base + 49#64, some (true, s.regs.rdi, 8))
      simp only [pc11, dst, BitVec.add_zero]
  have o12 : ObservedStep base a12 a13 (site 12) := by
    apply observeAt base a12 a13 (site 12) 12 loadedNext active pc12
    · omega
    · omega
    · omega
    · rfl
    · change (a12.rip, none) = (base + 53#64, none)
      rw [pc12]
  have o13 : ObservedStep base a13 a14 (site 13) := by
    apply observeAt base a13 a14 (site 13) 13 loadedNext active pc13
    · omega
    · omega
    · intro _; rw [returned]; exact entry.returnCanonical
    · rfl
    · change (a13.rip, some (false, t.regs.rsp, 8)) = (base + 55#64, some (false, s.regs.rsp, 8))
      rw [pc13, stack]
  refine ⟨a14, .next o11 (.next o12 (.next o13 (.done _))), returned, stored, rfl, ?_, running,
    ?_, rfl, fun _ _ => rfl⟩
  · change t.regs.rsp + 8 = _
    rw [stack]
  · intro r keep
    cases r <;> first | rfl | simp at keep

theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ u, Retires base (callTrace base s) s u ∧
      u.rip = s.mem.readSize .q s.regs.rsp ∧ u.mem = s.mem.writeSize .q s.regs.rdi (output s) ∧
      u.regs.rax = 0 ∧ u.regs.rsp = s.regs.rsp + 8 ∧ u.ms = s.ms ∧ GprsKept s u ∧
      u.mxcsr = (s.mxcsr ||| multiplicationFlags s) ||| comparisonFlags s ∧ XmmKept s u := by
  obtain ⟨a, first, apc, am, arun, aregs, alow, acut, aenv, aflags, avectors⟩ := first_prefix base s entry
  obtain ⟨b, middle, bpc, bm, brun, bgpr, bsp, blow, bdecision, bflags, bvectors⟩ :=
    middle_prefix base s a entry apc am arun aregs alow acut aenv
  obtain ⟨c, branch, cpc, cm, crun, cregs, clow, cflags, cvectors⟩ :=
    choose_output base s b entry bpc bm brun blow bdecision
  have rdi : c.regs.rdi = s.regs.rdi := by
    change c.regs.get .rdi = s.regs.get .rdi
    rw [cregs, bgpr .rdi (by simp), aregs]
  have rsp : c.regs.rsp = s.regs.rsp := (congrArg Regs.rsp cregs).trans bsp
  obtain ⟨final, tail, pc, mem, zero, stack, run, gprs, flags, vectors⟩ :=
    store_suffix base s c entry cpc (cm.trans bm) (crun.trans brun) rdi rsp clow
  refine ⟨final, ?_, pc, mem, zero, stack, run, ?_, ?_, ?_⟩
  · have trace := append first (append middle (append branch tail))
    unfold callTrace path
    cases h : below (product s) (threshold s) <;> simpa [product, h] using trace
  · intro r keep
    exact (gprs r keep).trans ((congrArg (fun f : Regs => f.get r) cregs).trans
      ((bgpr r keep).trans (congrArg (fun f : Regs => f.get r) aregs)))
  · rw [flags, cflags, bflags, aflags]
  · intro r keep
    rw [vectors r keep, cvectors r keep, bvectors r keep]
    apply avectors r
    intro h
    apply keep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    exact h.elim Or.inl (fun rest => Or.inr (rest.elim Or.inl (fun last => Or.inr (Or.inl last))))

end Libp2p.Decay.X86_64
