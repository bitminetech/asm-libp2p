import Proofs.HashX86_64Steps
import Std.Tactic.BVDecide
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.Hash.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient writeN_outside may_readN)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 0

def pcAt (base : Val) (i : Fin 14) : Val := atByte base offsets[i.val]

private theorem observeAt {base : Val} {initial s t : Cpu} (i : Fin 14) (index : Nat)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none) (pc : s.rip = pcAt base i)
    (validReturn : i.val = 13 → canonical (s.mem.readSize .q s.regs.rsp) = true)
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

private theorem nextPC {base old : Val} (i j : Fin 14) (n : Val) (pc : old = pcAt base i)
    (delta : BitVec.ofNat 64 offsets[i.val] + n = BitVec.ofNat 64 offsets[j.val]) :
    old + n = pcAt base j := by
  rw [pc]
  unfold pcAt atByte
  rw [BitVec.add_assoc, delta]

private theorem notRet {i : Fin 14} (notLast : i.val ≠ 13) (s : Cpu) :
    i.val = 13 → canonical (s.mem.readSize .q s.regs.rsp) = true :=
  fun yes => False.elim (notLast yes)

def preservedGprs := [GPR.rbx, .rbp, .r12, .r13, .r14, .r15]

structure Preserved (s t : Cpu) : Prop where
  env : ambient t = ambient s
  rsp : t.regs.rsp = s.regs.rsp
  gpr : ∀ r ∈ preservedGprs, t.regs.get r = s.regs.get r


structure LoopInv (base : Val) (initial : Cpu) (bytes : List UInt8)
    (i n : Nat) (s : Cpu) : Prop where
  pc : s.rip = pcAt base 3
  mem : s.mem = initial.mem
  running : s.ms = none
  kept : Preserved initial s
  count : i + n = bytes.length
  cursor : s.regs.rdi = atByte initial.regs.rdi i
  remaining : s.regs.rsi = BitVec.ofNat 64 n
  acc : s.regs.rax = (bytes.take i).foldl mix offsetBasis
  multiplier : s.regs.r8 = prime
  output : s.regs.rdx = initial.regs.rdx

private theorem entry_canon {base : Val} {s : Cpu} {bytes : List UInt8}
    (entry : Entry base s bytes) (i : Fin 14) : canonical (pcAt base i) = true :=
  entry.codeCanonical _ (List.getElem_mem i.isLt)

private theorem init (base : Val) (s : Cpu) (bytes : List UInt8) (e : Entry base s bytes) :
    ∃ next, Retires base (([0, 1, 2].map (·, 0)).map (eventAt base s)) s next ∧
      LoopInv base s bytes 0 bytes.length next := by
  let a := (s.setReg .q .rsi (BitVec.ofNat 64 bytes.length)).setRip (s.rip + 3)
  let b := effect 1 a
  let next := effect 2 b
  have pc0 : s.rip = pcAt base 0 := by simpa [pcAt, atByte, offsets] using e.pc
  have pc1 : a.rip = pcAt base 1 := nextPC 0 1 3 pc0 (by decide)
  have pc2 : b.rip = pcAt base 2 := nextPC 1 2 10 pc1 (by decide)
  have pc3 : next.rip = pcAt base 3 := nextPC 2 3 10 pc2 (by decide)
  have step0 : effect 0 s = a := by
    change (s.setReg .q .rsi (s.mem.readSize .q s.regs.rsi)).setRip (s.rip + 3) = a
    rw [e.count]
  have o0 := observeAt 0 0 (initial := s) e.loaded e.running pc0 (notRet (by decide) _)
    (by simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, eventAt, pc0, pcAt, offsets, Ea.addr, Ea.offset, Regs.get]) step0
  have o1 := observeAt 1 0 (initial := s) (s := a) e.loaded e.running pc1 (notRet (by decide) _)
    (by change (a.rip, []) = (pcAt base 1, []); rw [pc1]) (show effect 1 a = b from rfl)
  have o2 := observeAt 2 0 (initial := s) (s := b) e.loaded e.running pc2 (notRet (by decide) _)
    (by change (b.rip, []) = (pcAt base 2, []); rw [pc2]) (show effect 2 b = next from rfl)
  refine ⟨next, .next o0 (.next o1 (.next o2 (.done next))), pc3, rfl, e.running,
    ⟨rfl, rfl, ?_⟩, by simp, by change s.regs.rdi = atByte s.regs.rdi 0; simp [atByte], ?_, ?_, ?_, rfl⟩
  · intro r membership
    simp [preservedGprs] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  all_goals
    simp [next, b, a, effect, Cpu.setReg, Cpu.setRip, Regs.set, Value.trunc, Size.mask]
private theorem imageOut {base : Val} {s : Cpu} {b : List UInt8} (entry : Entry base s b) :
    ImageLoaded base (referenceMemory s b) := by
  unfold ImageLoaded at *
  have eq : memoryImage base (referenceMemory s b) = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro j member
    congr 1
    apply writeN_outside
    intro i fit hit
    exact entry.codeSeparate _ ⟨⟨i, fit⟩, rfl⟩ ⟨⟨j, List.mem_range.mp member⟩, hit.symm⟩
  rw [eq]
  exact entry.loaded

private theorem stackOut {base : Val} {s : Cpu} {b : List UInt8} (entry : Entry base s b) :
    (referenceMemory s b).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro j hj
  apply writeN_outside
  intro i hi hit
  exact entry.stackSeparate _ ⟨⟨i, hi⟩, rfl⟩ ⟨⟨j, hj⟩, hit.symm⟩

structure Completion (initial s : Cpu) (bytes : List UInt8) : Prop where
  pc : s.rip = initial.mem.readSize .q initial.regs.rsp
  status : s.regs.rax = 0
  sp : s.regs.rsp = initial.regs.rsp + 8
  running : s.ms = none
  mem : s.mem = referenceMemory initial bytes
  env : ambient s = ambient initial
  gpr : ∀ r ∈ preservedGprs, s.regs.get r = initial.regs.get r

private theorem finishCommon (base : Val) (initial s : Cpu) (b : List UInt8)
    (entry : Entry base initial b) (i : Nat)
    (pc : s.rip = pcAt base 11) (mem : s.mem = initial.mem) (live : s.ms = none)
    (kept : Preserved initial s) (out : s.regs.rdx = initial.regs.rdx)
    (value : s.regs.rax = digest b) :
    ∃ final, Retires base (([11, 12, 13].map (·, i)).map (eventAt base initial)) s final ∧
      Completion initial final b := by
  let a := effect 11 s
  let t := effect 12 a
  let final := effect 13 t
  have pc12 : a.rip = pcAt base 12 := nextPC 11 12 3 pc (by decide)
  have pc13 : t.rip = pcAt base 13 := nextPC 12 13 2 pc12 (by decide)
  have memA : a.mem = referenceMemory initial b := by
    change s.mem.writeSize .q s.regs.rdx s.regs.rax = _
    rw [out, mem, value]
    rfl
  have memT : t.mem = referenceMemory initial b := memA
  have rsp : t.regs.rsp = initial.regs.rsp := kept.rsp
  have validRet : canonical (t.mem.readSize .q t.regs.rsp) = true := by
    rw [memT, rsp, stackOut entry]
    exact entry.returnCanonical
  have o11 := observeAt 11 i (initial := initial) (s := s) (mem ▸ entry.loaded) live pc (notRet (by decide) _)
    (by change observation s instructions[11] = eventAt base initial (11, i)
        simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, eventAt, pc, pcAt, offsets, Ea.addr, Ea.offset, Regs.get, out] <;> rfl)
    (show effect 11 s = a from rfl)
  have o12 := observeAt 12 i (initial := initial) (s := a) (memA ▸ imageOut entry) live pc12 (notRet (by decide) _)
    (by change (a.rip, []) = (pcAt base 12, []); rw [pc12]) (show effect 12 a = t from rfl)
  have o13 := observeAt 13 i (initial := initial) (s := t) (memT ▸ imageOut entry) live pc13 (fun _ => validRet)
    (by change (t.rip, [(false, t.regs.rsp, 8)]) = (pcAt base 13, [(false, initial.regs.rsp, 8)])
        rw [pc13, rsp]) (show effect 13 t = final from rfl)
  refine ⟨final, .next o11 (.next o12 (.next o13 (.done final))), ?_⟩
  refine ⟨?_, rfl, ?_, live, memT, kept.env, ?_⟩
  · change t.mem.readSize .q t.regs.rsp = _
    rw [memT, rsp, stackOut entry]
  · change t.regs.rsp + 8 = _
    rw [rsp]
  · intro r member
    rw [← kept.gpr r member]
    simp [preservedGprs] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


private theorem testFlag (s : Cpu) :
    Cc.eval .e (effect 3 s).flags = (s.regs.rsi == 0) := by
  simp [effect, Cpu.setRip, Cpu.setFlags, Cc.eval, Flags.logic, Flags.fromResult,
    Value.isZero, ShellSize.X86_64.trunc_quad]

private theorem checkedRip (s : Cpu) (target : Val) (safe : canonical target = true) :
    s.setRipChecked target = s.setRip target := by
  simp [Cpu.setRipChecked, Cpu.setRip, safe]

private theorem finish (base : Val) (initial s : Cpu) (bytes : List UInt8) (i : Nat)
    (e : Entry base initial bytes) (inv : LoopInv base initial bytes i 0 s) :
    ∃ final, Retires base ((loopSites i 0).map (eventAt base initial)) s final ∧
      Completion initial final bytes := by
  let a := effect 3 s
  let b := a.setRip (pcAt base 11)
  have pc4 : a.rip = pcAt base 4 := nextPC 3 4 3 inv.pc (by decide)
  have take : Cc.eval .e a.flags = true := by simp [a, testFlag, inv.remaining]
  have jump : a.rip + 2 + 18 = pcAt base 11 := by
    rw [BitVec.add_assoc]
    exact nextPC 4 11 20 pc4 (by decide)
  have read : ImageLoaded base s.mem := inv.mem.symm ▸ e.loaded
  have o3 := observeAt 3 i (initial := initial) (s := s) read inv.running inv.pc (notRet (by decide) _)
    (by change (s.rip, []) = (pcAt base 3, []); rw [inv.pc]) (show effect 3 s = a from rfl)
  have o4 := observeAt 4 i (initial := initial) (s := a) read inv.running pc4 (notRet (by decide) _)
    (by change (a.rip, []) = (pcAt base 4, []); rw [pc4])
    (show effect 4 a = b from by
      change branch a .e 18 = b
      rw [branch, take, if_pos rfl, jump, checkedRip _ _ (entry_canon e 11)])
  have answer : b.regs.rax = digest bytes := by
    have all : i = bytes.length := by simpa using inv.count
    change s.regs.rax = _
    simpa [all, digest] using inv.acc
  obtain ⟨final, rest, doneState⟩ := finishCommon base initial b bytes e i rfl inv.mem inv.running
    ⟨inv.kept.env, inv.kept.rsp, inv.kept.gpr⟩ inv.output answer
  exact ⟨final, .next o3 (.next o4 rest), doneState⟩

private theorem advanceIndex (p : Val) (i : Nat) :
    atByte p i + 1 = atByte p (i + 1) := by
  simp [atByte, BitVec.ofNat_add, BitVec.add_assoc]

private theorem iteration (base : Val) (initial s : Cpu) (bytes : List UInt8) (i n : Nat)
    (e : Entry base initial bytes) (inv : LoopInv base initial bytes i (n + 1) s) :
    ∃ next, Retires base (([3, 4, 5, 6, 7, 8, 9, 10].map (·, i)).map (eventAt base initial)) s next ∧
      LoopInv base initial bytes (i + 1) n next := by
  have count := inv.count
  have within : i < bytes.length := by omega
  let value := bytes[i]
  let a := effect 3 s
  let b := a.setRip (a.rip + 2)
  let c := (b.setReg .d .rcx (value.toBitVec.setWidth 64)).setRip (b.rip + 3)
  let d := effect 6 c
  let f := effect 7 d
  let g := effect 8 f
  let h := effect 9 g
  let next := h.setRip (pcAt base 3)
  have pc4 : a.rip = pcAt base 4 := nextPC 3 4 3 inv.pc (by decide)
  have pc5 : b.rip = pcAt base 5 := nextPC 4 5 2 pc4 (by decide)
  have pc6 : c.rip = pcAt base 6 := nextPC 5 6 3 pc5 (by decide)
  have pc7 : d.rip = pcAt base 7 := nextPC 6 7 3 pc6 (by decide)
  have pc8 : f.rip = pcAt base 8 := nextPC 7 8 4 pc7 (by decide)
  have pc9 : g.rip = pcAt base 9 := nextPC 8 9 3 pc8 (by decide)
  have pc10 : h.rip = pcAt base 10 := nextPC 9 10 3 pc9 (by decide)
  have imageHere : ImageLoaded base s.mem := inv.mem.symm ▸ e.loaded
  have nonzero : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
    intro zero
    have equal := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat] at equal
    rw [Nat.mod_eq_of_lt] at equal
    · omega
    · have := e.countFit
      omega
  have skip : Cc.eval .e a.flags = false := by
    change Cc.eval .e (effect 3 s).flags = false
    rw [testFlag, inv.remaining]
    exact beq_eq_false_iff_ne.mpr nonzero
  have o3 := observeAt 3 i (initial := initial) (s := s) imageHere inv.running inv.pc (notRet (by decide) _)
    (by change (s.rip, []) = (pcAt base 3, []); rw [inv.pc]) (show effect 3 s = a from rfl)
  have o4 := observeAt 4 i (initial := initial) (s := a) imageHere inv.running pc4 (notRet (by decide) _)
    (by change (a.rip, []) = (pcAt base 4, []); rw [pc4])
    (show effect 4 a = b from by change branch a .e 18 = b; simp [branch, skip, b])
  have o5 := observeAt 5 i (initial := initial) (s := b) imageHere inv.running pc5 (notRet (by decide) _)
    (by change observation b instructions[5] = _
        have cursor : b.regs.rdi = atByte initial.regs.rdi i := inv.cursor
        simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess, eventAt, pc5, pcAt, offsets, Ea.addr, Ea.offset, Regs.get, cursor]
        )
    (show effect 5 b = c from by
      change (b.setReg .d .rcx (Value.zext .b (s.mem.readSize .b s.regs.rdi))).setRip (b.rip + 3) = c
      rw [inv.mem, inv.cursor, e.bytes ⟨i, within⟩]
      have exactByte : Value.zext .b (value.toBitVec.setWidth 64) =
          value.toBitVec.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        simp [Value.zext, Value.uval, Value.trunc, Size.mask, BitVec.toNat_and]
        rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt value.toBitVec.isLt
      change (b.setReg .d .rcx (Value.zext .b (value.toBitVec.setWidth 64))).setRip (b.rip + 3) = c
      rw [exactByte])
  have o6 := observeAt 6 i (initial := initial) (s := c) imageHere inv.running pc6 (notRet (by decide) _)
    (by change (c.rip, []) = (pcAt base 6, []); rw [pc6]) (show effect 6 c = d from rfl)
  have o7 := observeAt 7 i (initial := initial) (s := d) imageHere inv.running pc7 (notRet (by decide) _)
    (by change (d.rip, []) = (pcAt base 7, []); rw [pc7]) (show effect 7 d = f from rfl)
  have o8 := observeAt 8 i (initial := initial) (s := f) imageHere inv.running pc8 (notRet (by decide) _)
    (by change (f.rip, []) = (pcAt base 8, []); rw [pc8]) (show effect 8 f = g from rfl)
  have o9 := observeAt 9 i (initial := initial) (s := g) imageHere inv.running pc9 (notRet (by decide) _)
    (by change (g.rip, []) = (pcAt base 9, []); rw [pc9]) (show effect 9 g = h from rfl)

  have o10 := observeAt 10 i (initial := initial) (s := h) imageHere inv.running pc10 (notRet (by decide) _)
    (by change (h.rip, []) = (pcAt base 10, []); rw [pc10])
    (show effect 10 h = next from by
      rw [back_effect h inv.running, BitVec.add_assoc]
      have jump : h.rip + (2 + backJump) = pcAt base 3 := nextPC 10 3 _ pc10 (by decide)
      rw [jump, checkedRip _ _ (entry_canon e 3)])
  refine ⟨next, .next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.done next)))))))),
    rfl, inv.mem, inv.running, ⟨inv.kept.env, inv.kept.rsp, ?_⟩, by omega, ?_, ?_, ?_,
    inv.multiplier, inv.output⟩
  · intro r membership
    rw [← inv.kept.gpr r membership]
    simp [preservedGprs] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · change s.regs.rdi + 1 = _
    rw [inv.cursor, advanceIndex]
  · change s.regs.rsi - 1 = _
    rw [inv.remaining, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · rw [List.take_succ_eq_append_getElem within, List.foldl_append]
    have narrow (prior : Val) (v : BitVec 8) :
        Value.writeView .d prior (v.setWidth 64) = v.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      simp [Value.writeView, Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth]
      have small := v.isLt
      have masked := Nat.and_two_pow_sub_one_eq_mod v.toNat 32
      rw [show 2 ^ 32 - 1 = 4294967295 by decide,
        Nat.mod_eq_of_lt (show v.toNat < 2 ^ 32 by omega)] at masked
      simpa only [Nat.mod_eq_of_lt (show v.toNat < 18446744073709551616 by omega)] using masked
    have byteReg : c.regs.rcx = value.toBitVec.setWidth 64 := by
      simpa [c, Cpu.setReg, Cpu.setRip, Regs.set] using narrow b.regs.rcx value.toBitVec
    change (s.regs.rax ^^^ c.regs.rcx) * s.regs.r8 = _
    rw [byteReg, inv.multiplier, inv.acc]
    rfl

private theorem loop (base : Val) (initial : Cpu) (bytes : List UInt8) (e : Entry base initial bytes)
    (n i : Nat) (s : Cpu) (inv : LoopInv base initial bytes i n s) :
    ∃ final, Retires base ((loopSites i n).map (eventAt base initial)) s final ∧
      Completion initial final bytes := by
  induction n generalizing i s with
  | zero => exact finish base initial s bytes i e inv
  | succ n ih =>
    obtain ⟨next, before, invariant⟩ := iteration base initial s bytes i n e inv
    obtain ⟨final, suffix, finished⟩ := ih (i + 1) next invariant
    exact ⟨final, by simpa only [loopSites, List.map_append] using before.trans suffix, finished⟩

theorem execute (base : Val) (s : Cpu) (bytes : List UInt8) (e : Entry base s bytes) :
    ∃ final, Retires base (callTrace base s bytes) s final ∧ Completion s final bytes := by
  obtain ⟨afterSetup, before, inv⟩ := init base s bytes e
  obtain ⟨final, suffix, finished⟩ := loop base s bytes e bytes.length 0 afterSetup inv
  exact ⟨final, by simpa only [callTrace, List.map_append] using before.trans suffix, finished⟩

end Libp2p.Hash.X86_64
