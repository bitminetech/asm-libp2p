import Proofs.IdLessX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.IdLess.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient writeN_outside may_readN)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 0

def pcAt (base : Val) (i : Fin 25) : Val := atByte base offsets[i.val]

private theorem observeAt {base : Val} {initial s t : Cpu} (i : Fin 25) (index : Nat)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none) (pc : s.rip = pcAt base i)
    (validReturn : i.val = 24 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (event : observation s instructions[i.val] = eventAt base initial (i.val, index))
    (transition : effect i s = t) :
    ObservedStep base s t (eventAt base initial (i.val, index)) := by
  rw [← transition, ← instruction_effect i s running validReturn, ← event]
  exact .exec i running (by
    simpa only [getElem!_pos instructions i.val i.isLt] using fetch_site base s i.val i.isLt loaded pc)

theorem Retires.trans {base : Val} {xs ys : List Event} {s t u : Cpu}
    (front : Retires base xs s t) (suffix : Retires base ys t u) :
    Retires base (xs ++ ys) s u := by
  induction front with
  | done => exact suffix
  | next one _ rest => exact .next one (rest suffix)

private theorem wordNat {n : Nat} (h : n ≤ capacity) : (BitVec.ofNat 64 n).toNat = n := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

private theorem carry (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, ShellSize.X86_64.trunc_quad]

private theorem zeroCompare (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

private theorem above (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (! (Cc.eval .b (Flags.sub .q a b f)) && ! (Cc.eval .e (Flags.sub .q a b f))) = _
  rw [carry, zeroCompare]
  by_cases lt : a.toNat < b.toNat
  · simp [lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · by_cases eq : a = b
    · simp [eq]
    · have ne : a.toNat ≠ b.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
      have gt : b.toNat < a.toNat := by omega
      simp [lt, eq, gt]

private theorem nextPC {base old : Val} (i j : Fin 25) (n : Val) (pc : old = pcAt base i)
    (delta : BitVec.ofNat 64 offsets[i.val] + n = BitVec.ofNat 64 offsets[j.val]) :
    old + n = pcAt base j := by
  rw [pc]
  unfold pcAt atByte
  rw [BitVec.add_assoc, delta]

private theorem notRet {i : Fin 25} (notLast : i.val ≠ 24) (s : Cpu) :
    i.val = 24 → canonical (s.mem.readSize .q s.regs.rsp) = true :=
  fun yes => False.elim (notLast yes)

def preservedGprs := [GPR.rbx, .rbp, .r12, .r13, .r14, .r15]

structure Preserved (s t : Cpu) : Prop where
  env : ambient t = ambient s
  rsp : t.regs.rsp = s.regs.rsp
  gpr : ∀ r ∈ preservedGprs, t.regs.get r = s.regs.get r

structure LoopInv (base : Val) (initial : Cpu) (input : Input)
    (index : Nat) (left right : List UInt8) (s : Cpu) : Prop where
  pc : s.rip = pcAt base 6
  mem : s.mem = initial.mem
  running : s.ms = none
  preserved : Preserved initial s
  leftTail : left = input.left.drop index
  rightTail : right = input.right.drop index
  leftBound : index ≤ input.left.length
  rightBound : index ≤ input.right.length
  result : less input.left input.right = less left right
  lp : s.regs.rdi = atByte initial.regs.rdi index
  rp : s.regs.rdx = atByte initial.regs.rdx index
  ln : s.regs.rsi = BitVec.ofNat 64 input.left.length
  rn : s.regs.rcx = BitVec.ofNat 64 input.right.length
  limit : s.regs.r8 = BitVec.ofNat 64 (min left.length right.length)
  output : s.regs.r10 = initial.regs.r8

private theorem init (base : Val) (s : Cpu) (input : Input) (e : Entry base s input) :
    ∃ next, Retires base (([0, 1, 2, 3, 4, 5].map (·, 0)).map (eventAt base s)) s next ∧
      LoopInv base s input 0 input.left input.right next := by
  let l := BitVec.ofNat 64 input.left.length
  let r := BitVec.ofNat 64 input.right.length
  let a := (s.setReg .q .rsi l).setRip (s.rip + 3)
  let b := (a.setReg .q .rcx r).setRip (a.rip + 3)
  let c := effect 2 b
  let d := effect 3 c
  let f := effect 4 d
  let next := (f.setReg .q .r8 (BitVec.ofNat 64 (min input.left.length input.right.length))).setRip (f.rip + 4)
  have pc0 : s.rip = pcAt base 0 := by simpa [pcAt, atByte, offsets] using e.pc
  have pc1 : a.rip = pcAt base 1 := nextPC 0 1 3 pc0 (by decide)
  have pc2 : b.rip = pcAt base 2 := nextPC 1 2 3 pc1 (by decide)
  have pc3 : c.rip = pcAt base 3 := nextPC 2 3 3 pc2 (by decide)
  have pc4 : d.rip = pcAt base 4 := nextPC 3 4 3 pc3 (by decide)
  have pc5 : f.rip = pcAt base 5 := nextPC 4 5 3 pc4 (by decide)
  have pc6 : next.rip = pcAt base 6 := nextPC 5 6 4 pc5 (by decide)
  have step0 : effect 0 s = a := by
    change (s.setReg .q .rsi (s.mem.readSize .q s.regs.rsi)).setRip (s.rip + 3) = _
    rw [e.leftLength]
  have step1 : effect 1 a = b := by
    change (a.setReg .q .rcx (s.mem.readSize .q s.regs.rcx)).setRip (a.rip + 3) = _
    rw [e.rightLength]
  have phase : Cc.eval .a f.flags = decide (input.right.length < input.left.length) := by
    change Cc.eval .a (Flags.sub .q l r d.flags) = _
    rw [above, wordNat input.rightFits, wordNat input.leftFits]
  have step5 : effect 5 f = next := by
    change (f.setReg .q .r8 (if Cc.eval .a f.flags then r else l)).setRip (f.rip + 4) = _
    rw [phase]
    by_cases lt : input.right.length < input.left.length
    · simp [next, r, lt, Nat.min_eq_right (Nat.le_of_lt lt)]
    · simp [next, l, lt, Nat.min_eq_left (Nat.le_of_not_gt lt)]
  have rcx : a.regs.rcx = s.regs.rcx := rfl
  have o0 := observeAt 0 0 (initial := s) e.loaded e.running pc0 (notRet (by decide) _)
    (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, eventAt, pc0, pcAt, offsets, Ea.addr, Ea.offset, Regs.get]) step0
  have o1 := observeAt 1 0 (initial := s) (s := a) e.loaded e.running pc1 (notRet (by decide) _)
    (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, eventAt, pc1, pcAt, offsets, Ea.addr, Ea.offset, Regs.get, rcx]) step1
  have o2 := observeAt 2 0 (initial := s) (s := b) e.loaded e.running pc2 (notRet (by decide) _)
    (by change (b.rip, []) = (pcAt base 2, []); rw [pc2]) (show effect 2 b = c from rfl)
  have o3 := observeAt 3 0 (initial := s) (s := c) e.loaded e.running pc3 (notRet (by decide) _)
    (by change (c.rip, []) = (pcAt base 3, []); rw [pc3]) (show effect 3 c = d from rfl)
  have o4 := observeAt 4 0 (initial := s) (s := d) e.loaded e.running pc4 (notRet (by decide) _)
    (by change (d.rip, []) = (pcAt base 4, []); rw [pc4]) (show effect 4 d = f from rfl)
  have o5 := observeAt 5 0 (initial := s) (s := f) e.loaded e.running pc5 (notRet (by decide) _)
    (by change (f.rip, []) = (pcAt base 5, []); rw [pc5]) step5
  refine ⟨next, .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.done next)))))), ?_⟩
  refine ⟨pc6, rfl, e.running, ?_, rfl, rfl, Nat.zero_le _, Nat.zero_le _, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_⟩
    intro r membership
    simp [preservedGprs] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  · simp [atByte, next, f, d, c, b, a, effect, Cpu.setReg, Cpu.setRip, Regs.set]
  · simp [atByte, next, f, d, c, b, a, effect, Cpu.setReg, Cpu.setRip, Regs.set]

def resultMemory (s : Cpu) (less : Bool) : Mem :=
  s.mem.writeSize .q s.regs.r8 (if less then 1 else 0)

private theorem imageOut {base : Val} {s : Cpu} {b : Input} (entry : Entry base s b) (less : Bool) :
    ImageLoaded base (resultMemory s less) := by
  unfold ImageLoaded at *
  have eq : memoryImage base (resultMemory s less) = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro j member
    congr 1
    apply writeN_outside
    intro i fit hit
    exact entry.codeSeparate _ ⟨⟨i, fit⟩, rfl⟩ ⟨⟨j, List.mem_range.mp member⟩, hit.symm⟩
  rw [eq]
  exact entry.loaded

private theorem stackOut {base : Val} {s : Cpu} {b : Input} (entry : Entry base s b) (less : Bool) :
    (resultMemory s less).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro j hj
  apply writeN_outside
  intro i hi hit
  exact entry.stackSeparate _ ⟨⟨i, hi⟩, rfl⟩ ⟨⟨j, hj⟩, hit.symm⟩

structure Completion (initial s : Cpu) (less : Bool) : Prop where
  pc : s.rip = initial.mem.readSize .q initial.regs.rsp
  status : s.regs.rax = 0
  sp : s.regs.rsp = initial.regs.rsp + 8
  running : s.ms = none
  mem : s.mem = resultMemory initial less
  env : ambient s = ambient initial
  gpr : ∀ r ∈ preservedGprs, s.regs.get r = initial.regs.get r

private theorem finishCommon (base : Val) (initial s : Cpu) (b : Input)
    (entry : Entry base initial b) (i : Nat) (less : Bool)
    (pc : s.rip = pcAt base 22) (mem : s.mem = initial.mem) (live : s.ms = none)
    (kept : Preserved initial s) (out : s.regs.r10 = initial.regs.r8)
    (value : s.regs.rax = if less then 1 else 0) :
    ∃ final, Retires base (([22, 23, 24].map (·, i)).map (eventAt base initial)) s final ∧
      Completion initial final less := by
  let a := effect 22 s
  let t := effect 23 a
  let final := effect 24 t
  have pc23 : a.rip = pcAt base 23 := nextPC 22 23 3 pc (by decide)
  have pc24 : t.rip = pcAt base 24 := nextPC 23 24 2 pc23 (by decide)
  have memA : a.mem = resultMemory initial less := by
    change s.mem.writeSize .q s.regs.r10 s.regs.rax = _
    rw [out, mem, value]
    rfl
  have memT : t.mem = resultMemory initial less := memA
  have rsp : t.regs.rsp = initial.regs.rsp := kept.rsp
  have validRet : canonical (t.mem.readSize .q t.regs.rsp) = true := by
    rw [memT, rsp, stackOut entry less]
    exact entry.returnCanonical
  have o22 := observeAt 22 i (initial := initial) (s := s) (mem ▸ entry.loaded) live pc (notRet (by decide) _)
    (by change observation s instructions[22] = eventAt base initial (22, i)
        simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, eventAt, pc, pcAt, offsets, Ea.addr, Ea.offset, Regs.get, out] <;> rfl)
    (show effect 22 s = a from rfl)
  have o23 := observeAt 23 i (initial := initial) (s := a) (memA ▸ imageOut entry less) live pc23 (notRet (by decide) _)
    (by change (a.rip, []) = (pcAt base 23, []); rw [pc23]) (show effect 23 a = t from rfl)
  have o24 := observeAt 24 i (initial := initial) (s := t) (memT ▸ imageOut entry less) live pc24 (fun _ => validRet)
    (by change (t.rip, [(false, t.regs.rsp, 8)]) = (pcAt base 24, [(false, initial.regs.rsp, 8)])
        rw [pc24, rsp]) (show effect 24 t = final from rfl)
  refine ⟨final, .next o22 (.next o23 (.next o24 (.done final))), ?_⟩
  refine ⟨?_, rfl, ?_, live, memT, kept.env, ?_⟩
  · change t.mem.readSize .q t.regs.rsp = _
    rw [memT, rsp, stackOut entry less]
  · change t.regs.rsp + 8 = _
    rw [rsp]
  · intro r member
    rw [← kept.gpr r member]
    simp [preservedGprs] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem finish (base : Val) (initial s : Cpu) (b : Input)
    (entry : Entry base initial b) (i : Nat) (less : Bool)
    (pc : s.rip = pcAt base (if less then 21 else 19)) (mem : s.mem = initial.mem)
    (live : s.ms = none) (kept : Preserved initial s) (out : s.regs.r10 = initial.regs.r8) :
    ∃ final, Retires base ((finishSites less).map (eventAt base initial ∘ (·, i))) s final ∧
      Completion initial final less := by
  cases less with
  | true =>
    let a := effect 21 s
    have pc21 : s.rip = pcAt base 21 := pc
    have pc22 : a.rip = pcAt base 22 := nextPC 21 22 5 pc21 (by decide)
    have o21 := observeAt 21 i (initial := initial) (s := s) (mem ▸ entry.loaded) live pc21 (notRet (by decide) _)
      (by change (s.rip, []) = (pcAt base 21, []); rw [pc21]) (show effect 21 s = a from rfl)
    have keepA : Preserved initial a := by
      refine ⟨kept.env, kept.rsp, ?_⟩
      intro r member
      rw [← kept.gpr r member]
      simp [preservedGprs] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨final, tail, complete⟩ := finishCommon base initial a b entry i true pc22 mem live keepA out rfl
    exact ⟨final, .next o21 tail, complete⟩
  | false =>
    let a := effect 19 s
    let t := a.setRip (pcAt base 22)
    have pc19 : s.rip = pcAt base 19 := pc
    have pc20 : a.rip = pcAt base 20 := nextPC 19 20 2 pc19 (by decide)
    have target : a.rip + 2#64 + 5#64 = pcAt base 22 := by
      rw [BitVec.add_assoc]
      exact nextPC 20 22 7 pc20 (by decide)
    have step20 : effect 20 a = t := by
      change a.setRipChecked (a.rip + 2#64 + 5#64) = _
      rw [target]
      have canon : canonical (pcAt base 22) = true :=
        entry.codeCanonical 63 (by simp [offsets])
      simp [Cpu.setRipChecked, Cpu.setRip, canon, t]
    have o19 := observeAt 19 i (initial := initial) (s := s) (mem ▸ entry.loaded) live pc19 (notRet (by decide) _)
      (by change (s.rip, []) = (pcAt base 19, []); rw [pc19]) (show effect 19 s = a from rfl)
    have o20 := observeAt 20 i (initial := initial) (s := a) (mem ▸ entry.loaded) live pc20 (notRet (by decide) _)
      (by change (a.rip, []) = (pcAt base 20, []); rw [pc20]) step20
    have keepT : Preserved initial t := by
      refine ⟨kept.env, kept.rsp, ?_⟩
      intro r member
      rw [← kept.gpr r member]
      simp [preservedGprs] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨final, tail, complete⟩ := finishCommon base initial t b entry i false rfl mem live keepT out rfl
    exact ⟨final, .next o19 (.next o20 tail), complete⟩

private theorem checked {base : Val} {initial : Cpu} {input : Input}
    (entry : Entry base initial input) (s : Cpu) (i : Fin 25) :
    s.setRipChecked (pcAt base i) = s.setRip (pcAt base i) := by
  have h := entry.codeCanonical offsets[i.val] (List.getElem_mem i.isLt)
  simp [Cpu.setRipChecked, Cpu.setRip, pcAt, h]

private theorem zeroTest (s : Cpu) :
    Cc.eval .e (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags) = decide (s.regs.r8 = 0) := by
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  rfl

private theorem exhausted (base : Val) (initial s : Cpu) (input : Input)
    (entry : Entry base initial input) (index : Nat) (less : Bool)
    (pc : s.rip = pcAt base 17) (mem : s.mem = initial.mem) (live : s.ms = none)
    (kept : Preserved initial s) (out : s.regs.r10 = initial.regs.r8)
    (ln : s.regs.rsi = BitVec.ofNat 64 input.left.length)
    (rn : s.regs.rcx = BitVec.ofNat 64 input.right.length)
    (cmp : decide (input.left.length < input.right.length) = less) :
    ∃ final, Retires base ((([17, 18] ++ finishSites less).map (·, index)).map (eventAt base initial)) s final ∧
      Completion initial final less := by
  let a := effect 17 s
  let t := a.setRip (pcAt base (if less then 21 else 19))
  have pc18 : a.rip = pcAt base 18 := nextPC 17 18 3 pc (by decide)
  have condition : Cc.eval .b a.flags = less := by
    change Cc.eval .b (Flags.sub .q s.regs.rsi s.regs.rcx s.flags) = _
    rw [carry, ln, rn, wordNat input.leftFits, wordNat input.rightFits, cmp]
  have step18 : effect 18 a = t := by
    change branch a .b 4 = _
    unfold branch
    rw [condition]
    cases less with
    | false =>
      have target := nextPC 18 19 2#64 pc18 (by decide)
      simp [t, target]
    | true =>
      have target : a.rip + 2#64 + 4#64 = pcAt base 21 := by
        rw [BitVec.add_assoc]
        exact nextPC 18 21 6 pc18 (by decide)
      simp [t, target, checked entry]
  have o17 := observeAt 17 index (initial := initial) (s := s) (mem ▸ entry.loaded) live pc (notRet (by decide) _)
    (by change (s.rip, []) = (pcAt base 17, []); rw [pc]) (show effect 17 s = a from rfl)
  have o18 := observeAt 18 index (initial := initial) (s := a) (mem ▸ entry.loaded) live pc18 (notRet (by decide) _)
    (by change (a.rip, []) = (pcAt base 18, []); rw [pc18]) step18
  have keepT : Preserved initial t := ⟨kept.env, kept.rsp, kept.gpr⟩
  obtain ⟨final, tail, complete⟩ := finish base initial t input entry index less rfl mem live keepT out
  exact ⟨final, .next o17 (.next o18 (by simpa only [List.nil_append, List.map_map] using tail)), complete⟩

private theorem testLimit (base : Val) (initial s : Cpu) (b : Input)
    (e : Entry base initial b) (i : Nat) (empty : Bool)
    (pc : s.rip = pcAt base 6) (mem : s.mem = initial.mem) (live : s.ms = none)
    (condition : decide (s.regs.r8 = 0) = empty) :
    ∃ t, Retires base (([6, 7].map (·, i)).map (eventAt base initial)) s t ∧
      t.rip = pcAt base (if empty then 17 else 8) ∧
      t.mem = s.mem ∧ t.ms = s.ms ∧ t.regs = s.regs ∧ ambient t = ambient s := by
  let a := effect 6 s
  let t := a.setRip (pcAt base (if empty then 17 else 8))
  have pc7 : a.rip = pcAt base 7 := nextPC 6 7 3 pc (by decide)
  have tested : Cc.eval .e a.flags = empty := by
    change Cc.eval .e (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags) = _
    rw [zeroTest, condition]
  have step7 : effect 7 a = t := by
    change branch a .e 25 = _
    unfold branch
    rw [tested]
    cases empty with
    | false =>
      have target := nextPC 7 8 2#64 pc7 (by decide)
      simp [t, target]
    | true =>
      have target : a.rip + 2#64 + 25#64 = pcAt base 17 := by
        rw [BitVec.add_assoc]
        exact nextPC 7 17 27 pc7 (by decide)
      simp [t, target, checked e]
  have o6 := observeAt 6 i (initial := initial) (s := s) (mem ▸ e.loaded) live pc (notRet (by decide) _)
    (by change (s.rip, []) = (pcAt base 6, []); rw [pc]) (show effect 6 s = a from rfl)
  have o7 := observeAt 7 i (initial := initial) (s := a) (mem ▸ e.loaded) live pc7 (notRet (by decide) _)
    (by change (a.rip, []) = (pcAt base 7, []); rw [pc7]) step7
  exact ⟨t, .next o6 (.next o7 (.done t)), rfl, rfl, rfl, rfl, rfl⟩

private theorem byteValue (x : UInt8) : Value.zext .b (x.toBitVec.setWidth 64) = x.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Value.zext, Value.uval, Value.trunc, Size.mask, BitVec.toNat_and]
  rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

private theorem byte_write (x : UInt8) : Value.trunc .d (x.toBitVec.setWidth 64) = x.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth]
  have h := x.toBitVec.isLt
  have eq := Nat.and_two_pow_sub_one_eq_mod (x.toBitVec.toNat) 32
  rw [show 2^32 - 1 = 4294967295 by decide, Nat.mod_eq_of_lt (show x.toBitVec.toNat < 2^32 by omega)] at eq
  exact eq

private theorem byte_carry (x y : UInt8) (f : Flags) :
    Cc.eval .b (Flags.sub .d (x.toBitVec.setWidth 64) (y.toBitVec.setWidth 64) f) =
      decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, byte_write, BitVec.toNat_setWidth]

private theorem byte_above (x y : UInt8) (f : Flags) :
    Cc.eval .a (Flags.sub .d (x.toBitVec.setWidth 64) (y.toBitVec.setWidth 64) f) =
      decide (y.toNat < x.toNat) := by
  change (!Cc.eval .b (Flags.sub .d _ _ f) && !Cc.eval .e (Flags.sub .d _ _ f)) = _
  rw [byte_carry]
  have zero : Cc.eval .e (Flags.sub .d (x.toBitVec.setWidth 64) (y.toBitVec.setWidth 64) f) =
      decide (x.toNat = y.toNat) := by
    simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, beq_iff_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro eq
      have test := congrArg BitVec.toNat eq
      simp only [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_setWidth] at test
      have lx : x.toNat < 256 := x.toBitVec.isLt
      have ly : y.toNat < 256 := y.toBitVec.isLt
      simp [BitVec.toNat_ofNat, Nat.and_assoc] at test
      change (((2 ^ 64 - y.toNat + x.toNat) % (2 ^ 64)) &&& 4294967295) = 0 at test
      rw [show (4294967295 : Nat) = 2^32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at test
      change x.toNat = y.toNat
      omega
    · intro eq
      have bits : x.toBitVec = y.toBitVec := BitVec.eq_of_toNat_eq eq
      rw [bits, BitVec.sub_self]
      rfl
  rw [zero]
  by_cases lt : x.toNat < y.toNat
  · simp [lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · by_cases eq : x.toNat = y.toNat
    · simp [eq]
    · have gt : y.toNat < x.toNat := by omega
      simp [lt, gt, eq]

structure Compared (base : Val) (initial : Cpu) (b : Input)
    (index : Nat) (x y : UInt8) (before after : Cpu) : Prop where
  pc : after.rip = pcAt base 13
  mem : after.mem = initial.mem
  live : after.ms = none
  kept : Preserved initial after
  lp : after.regs.rdi = atByte initial.regs.rdi (index + 1)
  rp : after.regs.rdx = atByte initial.regs.rdx (index + 1)
  ln : after.regs.rsi = BitVec.ofNat 64 b.left.length
  rn : after.regs.rcx = BitVec.ofNat 64 b.right.length
  out : after.regs.r10 = initial.regs.r8
  limit : after.regs.r8 = before.regs.r8
  below : Cc.eval .b after.flags = decide (x.toNat < y.toNat)
  above : Cc.eval .a after.flags = decide (y.toNat < x.toNat)

private theorem scan (base : Val) (initial s : Cpu) (input : Input)
    (entry : Entry base initial input) (i : Nat) (x y : UInt8)
    (il : i < input.left.length) (ir : i < input.right.length)
    (xl : input.left[i] = x) (yr : input.right[i] = y)
    (pc : s.rip = pcAt base 8) (mem : s.mem = initial.mem) (live : s.ms = none)
    (kept : Preserved initial s) (out : s.regs.r10 = initial.regs.r8)
    (lp : s.regs.rdi = atByte initial.regs.rdi i) (rp : s.regs.rdx = atByte initial.regs.rdx i)
    (ln : s.regs.rsi = BitVec.ofNat 64 input.left.length)
    (rn : s.regs.rcx = BitVec.ofNat 64 input.right.length) :
    ∃ t, Retires base (([8, 9, 10, 11, 12].map (·, i)).map (eventAt base initial)) s t ∧
      Compared base initial input i x y s t := by
  let a := (s.setReg .d .rax (x.toBitVec.setWidth 64)).setRip (s.rip + 3)
  let b := (a.setReg .d .r9 (y.toBitVec.setWidth 64)).setRip (a.rip + 4)
  let c := effect 10 b
  let d := effect 11 c
  let t := (d.setFlags (Flags.sub .d (x.toBitVec.setWidth 64) (y.toBitVec.setWidth 64) d.flags)).setRip (d.rip + 3)
  have pc9 : a.rip = pcAt base 9 := nextPC 8 9 3 pc (by decide)
  have pc10 : b.rip = pcAt base 10 := nextPC 9 10 4 pc9 (by decide)
  have pc11 : c.rip = pcAt base 11 := nextPC 10 11 3 pc10 (by decide)
  have pc12 : d.rip = pcAt base 12 := nextPC 11 12 3 pc11 (by decide)
  have pc13 : t.rip = pcAt base 13 := nextPC 12 13 3 pc12 (by decide)
  have leftByte : s.mem.readSize .b s.regs.rdi = x.toBitVec.setWidth 64 := by
    rw [lp, mem, entry.leftData ⟨i, il⟩]
    exact congrArg (fun k : UInt8 => k.toBitVec.setWidth 64) xl
  have rightByte : a.mem.readSize .b a.regs.rdx = y.toBitVec.setWidth 64 := by
    change s.mem.readSize .b s.regs.rdx = _
    rw [rp, mem, entry.rightData ⟨i, ir⟩]
    exact congrArg (fun k : UInt8 => k.toBitVec.setWidth 64) yr
  have step8 : effect 8 s = a := by
    change (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b s.regs.rdi))).setRip _ = _
    rw [leftByte, byteValue]
  have step9 : effect 9 a = b := by
    change (a.setReg .d .r9 (Value.zext .b (a.mem.readSize .b a.regs.rdx))).setRip _ = _
    rw [rightByte, byteValue]
  have ax : d.regs.rax = x.toBitVec.setWidth 64 := by
    change Value.trunc .d (x.toBitVec.setWidth 64) = _
    exact byte_write x
  have r9 : d.regs.r9 = y.toBitVec.setWidth 64 := by
    change Value.trunc .d (y.toBitVec.setWidth 64) = _
    exact byte_write y
  have step12 : effect 12 d = t := by
    change (d.setFlags (Flags.sub .d (Value.trunc .d d.regs.rax) (Value.trunc .d d.regs.r9) d.flags)).setRip _ = _
    rw [ax, r9, byte_write x, byte_write y]
  have ap : a.regs.rdx = atByte initial.regs.rdx i := rp
  have o8 := observeAt 8 i (initial := initial) (s := s) (mem ▸ entry.loaded) live pc (notRet (by decide) _)
    (by change observation s instructions[8] = eventAt base initial (8, i)
        simp [observation, instructions, sites, YamuxHeader.X86_64.operandAccess, eventAt,
          pc, pcAt, offsets, Ea.addr, Ea.offset, Regs.get, lp] <;> rfl) step8
  have o9 := observeAt 9 i (initial := initial) (s := a) (mem ▸ entry.loaded) live pc9 (notRet (by decide) _)
    (by change observation a instructions[9] = eventAt base initial (9, i)
        simp [observation, instructions, sites, YamuxHeader.X86_64.operandAccess, eventAt,
          pc9, pcAt, offsets, Ea.addr, Ea.offset, Regs.get, ap] <;> rfl) step9
  have o10 := observeAt 10 i (initial := initial) (s := b) (mem ▸ entry.loaded) live pc10 (notRet (by decide) _)
    (by change (b.rip, []) = (pcAt base 10, []); rw [pc10]) (show effect 10 b = c from rfl)
  have o11 := observeAt 11 i (initial := initial) (s := c) (mem ▸ entry.loaded) live pc11 (notRet (by decide) _)
    (by change (c.rip, []) = (pcAt base 11, []); rw [pc11]) (show effect 11 c = d from rfl)
  have o12 := observeAt 12 i (initial := initial) (s := d) (mem ▸ entry.loaded) live pc12 (notRet (by decide) _)
    (by change (d.rip, []) = (pcAt base 12, []); rw [pc12]) step12
  refine ⟨t, .next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.done t))))),
    pc13, mem, live, ?_, ?_, ?_, ln, rn, out, rfl, byte_carry x y d.flags, byte_above x y d.flags⟩
  · refine ⟨kept.env, kept.rsp, ?_⟩
    intro r member
    rw [← kept.gpr r member]
    simp [preservedGprs] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · change s.regs.rdi + 1#64 = _
    rw [lp]
    simp [atByte, BitVec.ofNat_add, BitVec.add_assoc]
  · change s.regs.rdx + 1#64 = _
    rw [rp]
    simp [atByte, BitVec.ofNat_add, BitVec.add_assoc]

private theorem atEnd (base : Val) (initial s : Cpu) (input : Input)
    (entry : Entry base initial input) (i : Nat) (l r : List UInt8)
    (inv : LoopInv base initial input i l r s) (zero : min l.length r.length = 0) (result : Bool)
    (cmp : decide (input.left.length < input.right.length) = result) :
    ∃ final, Retires base ((([6, 7, 17, 18] ++ finishSites result).map (·, i)).map (eventAt base initial)) s final ∧
      Completion initial final result := by
  obtain ⟨t, first, pc, mem, live, regs, env⟩ := testLimit base initial s input entry i true inv.pc inv.mem inv.running
    (by rw [inv.limit, zero]; rfl)
  have keep : Preserved initial t := by
    refine ⟨env.trans inv.preserved.env, ?_, ?_⟩
    · rw [regs]; exact inv.preserved.rsp
    · intro r member; rw [regs]; exact inv.preserved.gpr r member
  obtain ⟨final, last, doneState⟩ := exhausted base initial t input entry i result pc
    (mem.trans inv.mem) (live.trans inv.running) keep
    (by rw [regs]; exact inv.output) (by rw [regs]; exact inv.ln) (by rw [regs]; exact inv.rn) cmp
  exact ⟨final, by simpa [List.map_append] using first.trans last, doneState⟩

private theorem lessStep (base : Val) (initial s : Cpu) (input : Input)
    (entry : Entry base initial input) (i : Nat) (pc : s.rip = pcAt base 13)
    (mem : s.mem = initial.mem) (live : s.ms = none) (take : Bool)
    (condition : Cc.eval .b s.flags = take) :
    ∃ t, ObservedStep base s t (eventAt base initial (13, i)) ∧
      t = s.setRip (pcAt base (if take then 21 else 14)) := by
  let t := s.setRip (pcAt base (if take then 21 else 14))
  refine ⟨t, observeAt 13 i (mem ▸ entry.loaded) live pc (notRet (by decide) _) ?_ ?_, rfl⟩
  · change (s.rip, []) = (pcAt base 13, [])
    rw [pc]
  · change branch s .b 16 = t
    unfold branch
    rw [condition]
    cases take with
    | false =>
      have target := nextPC 13 14 2#64 pc (by decide)
      simp [target, t]
    | true =>
      have target : s.rip + 2#64 + 16#64 = pcAt base 21 := by
        rw [BitVec.add_assoc]
        exact nextPC 13 21 18 pc (by decide)
      simp [target, t, checked entry]

private theorem greaterStep (base : Val) (initial s : Cpu) (input : Input)
    (entry : Entry base initial input) (i : Nat) (pc : s.rip = pcAt base 14)
    (mem : s.mem = initial.mem) (live : s.ms = none) (take : Bool)
    (condition : Cc.eval .a s.flags = take) :
    ∃ t, ObservedStep base s t (eventAt base initial (14, i)) ∧
      t = s.setRip (pcAt base (if take then 19 else 15)) := by
  let t := s.setRip (pcAt base (if take then 19 else 15))
  refine ⟨t, observeAt 14 i (mem ▸ entry.loaded) live pc (notRet (by decide) _) ?_ ?_, rfl⟩
  · change (s.rip, []) = (pcAt base 14, [])
    rw [pc]
  · change branch s .a 10 = t
    unfold branch
    rw [condition]
    cases take with
    | false =>
      have target := nextPC 14 15 2#64 pc (by decide)
      simp [target, t]
    | true =>
      have target : s.rip + 2#64 + 10#64 = pcAt base 19 := by
        rw [BitVec.add_assoc]
        exact nextPC 14 19 12 pc (by decide)
      simp [target, t, checked entry]

private theorem keptRip {s t : Cpu} (h : Preserved s t) (pc : Val) :
    Preserved s (t.setRip pc) := ⟨h.env, h.rsp, h.gpr⟩

private theorem nextIteration (base : Val) (initial s : Cpu) (input : Input)
    (entry : Entry base initial input) (i n : Nat) (pc : s.rip = pcAt base 15)
    (mem : s.mem = initial.mem) (live : s.ms = none) (limit : s.regs.r8 = BitVec.ofNat 64 (n + 1)) :
    ∃ t, Retires base (([15, 16].map (·, i)).map (eventAt base initial)) s t ∧
      t = (((s.setFlags (Flags.dec .q s.regs.r8 s.flags)).setReg .q .r8
        (BitVec.ofNat 64 n)).setRip (pcAt base 6)) := by
  let c := (s.setFlags (Flags.dec .q s.regs.r8 s.flags)).setReg .q .r8 (BitVec.ofNat 64 n)
  let a := c.setRip (s.rip + 3)
  let t := a.setRip (pcAt base 6)
  have pc16 : a.rip = pcAt base 16 := nextPC 15 16 3 pc (by decide)
  have step15 : effect 15 s = a := by
    change ((s.setFlags (Flags.dec .q s.regs.r8 s.flags)).setReg .q .r8 (s.regs.r8 - 1#64)).setRip _ = _
    have pre : s.regs.r8 - 1#64 = BitVec.ofNat 64 n := by
      rw [limit, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    rw [pre]
  have step16 : effect 16 a = t := by
    rw [back_effect a live, BitVec.add_assoc, nextPC 16 6 (2 + backJump) pc16 (by decide +kernel)]
    exact checked entry a 6
  have o15 := observeAt 15 i (initial := initial) (s := s) (mem ▸ entry.loaded) live pc (notRet (by decide) _)
    (by change (s.rip, []) = (pcAt base 15, []); rw [pc]) step15
  have o16 := observeAt 16 i (initial := initial) (s := a) (mem ▸ entry.loaded) live pc16 (notRet (by decide) _)
    (by change (a.rip, []) = (pcAt base 16, []); rw [pc16]) step16
  exact ⟨t, .next o15 (.next o16 (.done t)), rfl⟩

private theorem loop (base : Val) (initial : Cpu) (input : Input) (entry : Entry base initial input)
    (left right : List UInt8) (i : Nat) (s : Cpu)
    (inv : LoopInv base initial input i left right s) :
    ∃ final, Retires base ((loopSites i left right).map (eventAt base initial)) s final ∧
      Completion initial final (less input.left input.right) := by
  have lenL := congrArg List.length inv.leftTail
  have lenR := congrArg List.length inv.rightTail
  have boundL := inv.leftBound
  have boundR := inv.rightBound
  simp only [List.length_drop] at lenL lenR
  induction left generalizing right i s with
  | nil =>
    cases right with
    | nil =>
      have cmp : ¬input.left.length < input.right.length := by simp at lenL lenR; omega
      rw [inv.result]
      exact atEnd base initial s input entry i [] [] inv (by simp) false (by simp [cmp])
    | cons y ys =>
      have cmp : input.left.length < input.right.length := by simp at lenL lenR; omega
      rw [inv.result]
      exact atEnd base initial s input entry i [] (y :: ys) inv (by simp) true (by simp [cmp])
  | cons x xs ih =>
    cases right with
    | nil =>
      have cmp : ¬input.left.length < input.right.length := by simp at lenL lenR; omega
      rw [inv.result]
      exact atEnd base initial s input entry i (x :: xs) [] inv (by simp) false (by simp [cmp])
    | cons y ys =>
      simp only [List.length_cons] at lenL lenR
      have il : i < input.left.length := by omega
      have ir : i < input.right.length := by omega
      have xl : input.left[i] = x := by
        have eq := congrArg (fun l : List UInt8 => l[0]?) inv.leftTail
        simpa [List.getElem?_drop, List.getElem?_eq_getElem il] using eq.symm
      have yr : input.right[i] = y := by
        have eq := congrArg (fun l : List UInt8 => l[0]?) inv.rightTail
        simpa [List.getElem?_drop, List.getElem?_eq_getElem ir] using eq.symm
      have nonempty : s.regs.r8 ≠ 0#64 := by
        rw [inv.limit, List.length_cons, List.length_cons, Nat.add_min_add_right]
        have hi : min xs.length ys.length + 1 ≤ capacity := by
          have fit := input.leftFits
          have le := Nat.min_le_left xs.length ys.length
          omega
        intro eq
        have zero := congrArg BitVec.toNat eq
        rw [wordNat hi] at zero
        change min xs.length ys.length + 1 = 0 at zero
        omega
      obtain ⟨t, tested, pc, mem, live, reg, env⟩ := testLimit base initial s input entry i false inv.pc inv.mem inv.running
        (by simp [nonempty])
      have keepT : Preserved initial t := by
        refine ⟨env.trans inv.preserved.env, ?_, ?_⟩
        · rw [reg]; exact inv.preserved.rsp
        · intro r member; rw [reg]; exact inv.preserved.gpr r member
      obtain ⟨c, scanned, fact⟩ := scan base initial t input entry i x y il ir xl yr pc
        (mem.trans inv.mem) (live.trans inv.running) keepT (by rw [reg]; exact inv.output)
        (by rw [reg]; exact inv.lp) (by rw [reg]; exact inv.rp) (by rw [reg]; exact inv.ln)
        (by rw [reg]; exact inv.rn)
      by_cases lt : x.toNat < y.toNat
      · obtain ⟨d, step, rfl⟩ := lessStep base initial c input entry i fact.pc fact.mem fact.live true (by simp [fact.below, lt])
        obtain ⟨final, ending, complete⟩ := finish base initial (c.setRip (pcAt base 21)) input entry i true
          rfl fact.mem fact.live (keptRip fact.kept _) fact.out
        have result : less input.left input.right = true := by
          rw [inv.result]
          have ne : x ≠ y := fun eq => Nat.ne_of_lt lt (congrArg UInt8.toNat eq)
          simp [less, ne, lt]
        refine ⟨final, ?_, result.symm ▸ complete⟩
        simpa [loopSites, lt, List.map_append, List.map_map] using
          tested.trans (scanned.trans (.next step ending))
      · obtain ⟨d, step, rfl⟩ := lessStep base initial c input entry i fact.pc fact.mem fact.live false (by simp [fact.below, lt])
        let d := c.setRip (pcAt base 14)
        by_cases gt : y.toNat < x.toNat
        · obtain ⟨q, stepB, rfl⟩ := greaterStep base initial d input entry i rfl fact.mem fact.live true (by simp [d, Cpu.setRip, fact.above, gt])
          obtain ⟨final, ending, complete⟩ := finish base initial (d.setRip (pcAt base 19)) input entry i false
            rfl fact.mem fact.live (keptRip (keptRip fact.kept _) _) fact.out
          have result : less input.left input.right = false := by
            rw [inv.result]
            have ne : x ≠ y := fun eq => Nat.ne_of_gt gt (congrArg UInt8.toNat eq)
            simp [less, ne, lt]
          refine ⟨final, ?_, result.symm ▸ complete⟩
          simpa [loopSites, lt, gt, List.map_append, List.map_map] using
            tested.trans (scanned.trans (.next step (.next stepB ending)))
        · obtain ⟨q, stepB, rfl⟩ := greaterStep base initial d input entry i rfl fact.mem fact.live false (by simp [d, Cpu.setRip, fact.above, gt])
          let q := d.setRip (pcAt base 15)
          have limit : q.regs.r8 = BitVec.ofNat 64 (min xs.length ys.length + 1) := by
            change c.regs.r8 = _
            rw [fact.limit, reg, inv.limit]
            simp [Nat.add_min_add_right]
          obtain ⟨next, advance, rfl⟩ := nextIteration base initial q input entry i _ rfl fact.mem fact.live limit
          let next := ((q.setFlags (Flags.dec .q q.regs.r8 q.flags)).setReg .q .r8
            (BitVec.ofNat 64 (min xs.length ys.length))).setRip (pcAt base 6)
          have kept : Preserved initial next := by
            refine ⟨fact.kept.env, fact.kept.rsp, ?_⟩
            intro r member
            rw [← fact.kept.gpr r member]
            simp [preservedGprs] at member
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          have tailLeft : xs = input.left.drop (i + 1) := by
            rw [← List.drop_drop, ← inv.leftTail]; rfl
          have tailRight : ys = input.right.drop (i + 1) := by
            rw [← List.drop_drop, ← inv.rightTail]; rfl
          have sameResult : less input.left input.right = less xs ys := by
            rw [inv.result]
            have eq : x = y := UInt8.toNat_inj.mp (by omega)
            simp [less, eq]
          have nextInv : LoopInv base initial input (i + 1) xs ys next :=
            ⟨rfl, fact.mem, fact.live, kept, tailLeft, tailRight, il, ir, sameResult,
              fact.lp, fact.rp, fact.ln, fact.rn, rfl, fact.out⟩
          obtain ⟨final, rest, doneState⟩ := ih ys (i + 1) next nextInv il ir (by
            have eq := congrArg List.length tailLeft
            simpa [List.length_drop] using eq) (by
            have eq := congrArg List.length tailRight
            simpa [List.length_drop] using eq)
          refine ⟨final, ?_, doneState⟩
          simpa [loopSites, lt, gt, List.map_append, List.map_map] using
            tested.trans (scanned.trans (.next step (.next stepB (advance.trans rest))))

theorem executes (base : Val) (s : Cpu) (input : Input) (entry : Entry base s input) :
    ∃ final, Retires base (callTrace base s input) s final ∧ Completion s final (less input.left input.right) := by
  obtain ⟨next, first, inv⟩ := init base s input entry
  obtain ⟨final, rest, doneState⟩ := loop base s input entry input.left input.right 0 next inv
  exact ⟨final, by simpa [callTrace, List.map_append] using first.trans rest, doneState⟩

end Libp2p.IdLess.X86_64
