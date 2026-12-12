import Proofs.QReasonX86_64Steps
import Requirements.QReasonX86_64
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.QReason.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

private theorem writeLeavesImage (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rsi v) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.codeSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem writeLeavesReturn (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    (s.mem.writeSize .q s.regs.rsi v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.outputSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem observeAt {base input output stack : Val} {s : Cpu} (i : Fin 14)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base input output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base input output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

private theorem compare_z (left right : Val) (flags : Flags) :
    (Flags.sub .q left right flags).zf = (left == right) := by
  simp only [Flags.sub, Flags.subResult, Flags.fromResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, BitVec.sub_eq_iff_eq_add, show (0 : Val) + right = right from BitVec.zero_add right, beq_iff_eq]

private theorem output_memory (s : Cpu) (value : Val)
    (correct : value = resultReason s) :
    s.mem.writeSize .q s.regs.rsi value = referenceMemory s :=
  congrArg (s.mem.writeSize .q s.regs.rsi) correct

private theorem append_retires {base : Val} {s t u : Cpu} {head tail : List Event}
    (a : Retires base head s t) (b : Retires base tail t u) :
    Retires base (head ++ tail) s u := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

private def Kept (s t : Cpu) : Prop :=
  ∀ r : GPR, r ∉ ([.rax, .rsp, .rdi, .rdx] : List GPR) →
    t.regs.get r = s.regs.get r

private theorem Kept.trans {s t u : Cpu} (a : Kept s t) (b : Kept t u) : Kept s u :=
  fun r keep => (b r keep).trans (a r keep)

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem compute (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ t, Retires base ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map
        (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) s t ∧
      t.rip = base + 47#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rax = resultReason s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      Kept s t ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  let a0 := s
  let a1 := effect 0 a0
  let a2 := effect 1 a1
  let a3 := effect 2 a2
  let a4 := effect 3 a3
  let a5 := effect 4 a4
  let a6 := effect 5 a5
  let a7 := effect 6 a6
  let a8 := effect 7 a7
  let a9 := effect 8 a8
  let a10 := effect 9 a9
  let a11 := effect 10 a10
  let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a1.rip = base + 3#64 := by
    change a0.rip + 3#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.rip = base + 8#64 := by
    change a1.rip + 5#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : a3.rip = base + 13#64 := by
    change a2.rip + 5#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : a4.rip = base + 17#64 := by
    change a3.rip + 4#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : a5.rip = base + 21#64 := by
    change a4.rip + 4#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : a6.rip = base + 26#64 := by
    change a5.rip + 5#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : a7.rip = base + 30#64 := by
    change a6.rip + 4#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : a8.rip = base + 34#64 := by
    change a7.rip + 4#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have pc9 : a9.rip = base + 39#64 := by
    change a8.rip + 5#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have pc10 : a10.rip = base + 43#64 := by
    change a9.rip + 4#64 = _
    rw [pc9, BitVec.add_assoc]
    rfl
  have pc11 : a11.rip = base + 47#64 := by
    change a10.rip + 4#64 = _
    rw [pc10, BitVec.add_assoc]
    rfl
  have f0 := fetch_site base a0 0 (by decide) entry.loaded pc0
  have h0 : step instructions[0]! a0 = a1 :=
    instruction_effect 0 a0 entry.running (fun bad => nomatch bad)
  have o0 : ObservedStep base a0 a1 (event 0) := by
    rw [← h0]
    apply observeAt 0 (s := a0) entry.running f0
    change (a0.rip, [(false, s.regs.rdi + 0#64 + 0#64, 8)]) = _
    rw [pc0]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f1 := fetch_site base a1 1 (by decide) entry.loaded pc1
  have h1 : step instructions[1]! a1 = a2 :=
    instruction_effect 1 a1 entry.running (fun bad => nomatch bad)
  have o1 : ObservedStep base a1 a2 (event 1) := by
    rw [← h1]
    apply observeAt 1 (s := a1) entry.running f1
    change (a1.rip, []) = _
    rw [pc1]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f2 := fetch_site base a2 2 (by decide) entry.loaded pc2
  have h2 : step instructions[2]! a2 = a3 :=
    instruction_effect 2 a2 entry.running (fun bad => nomatch bad)
  have o2 : ObservedStep base a2 a3 (event 2) := by
    rw [← h2]
    apply observeAt 2 (s := a2) entry.running f2
    change (a2.rip, []) = _
    rw [pc2]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f3 := fetch_site base a3 3 (by decide) entry.loaded pc3
  have h3 : step instructions[3]! a3 = a4 :=
    instruction_effect 3 a3 entry.running (fun bad => nomatch bad)
  have o3 : ObservedStep base a3 a4 (event 3) := by
    rw [← h3]
    apply observeAt 3 (s := a3) entry.running f3
    change (a3.rip, []) = _
    rw [pc3]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f4 := fetch_site base a4 4 (by decide) entry.loaded pc4
  have h4 : step instructions[4]! a4 = a5 :=
    instruction_effect 4 a4 entry.running (fun bad => nomatch bad)
  have o4 : ObservedStep base a4 a5 (event 4) := by
    rw [← h4]
    apply observeAt 4 (s := a4) entry.running f4
    change (a4.rip, []) = _
    rw [pc4]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f5 := fetch_site base a5 5 (by decide) entry.loaded pc5
  have h5 : step instructions[5]! a5 = a6 :=
    instruction_effect 5 a5 entry.running (fun bad => nomatch bad)
  have o5 : ObservedStep base a5 a6 (event 5) := by
    rw [← h5]
    apply observeAt 5 (s := a5) entry.running f5
    change (a5.rip, []) = _
    rw [pc5]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f6 := fetch_site base a6 6 (by decide) entry.loaded pc6
  have h6 : step instructions[6]! a6 = a7 :=
    instruction_effect 6 a6 entry.running (fun bad => nomatch bad)
  have o6 : ObservedStep base a6 a7 (event 6) := by
    rw [← h6]
    apply observeAt 6 (s := a6) entry.running f6
    change (a6.rip, []) = _
    rw [pc6]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f7 := fetch_site base a7 7 (by decide) entry.loaded pc7
  have h7 : step instructions[7]! a7 = a8 :=
    instruction_effect 7 a7 entry.running (fun bad => nomatch bad)
  have o7 : ObservedStep base a7 a8 (event 7) := by
    rw [← h7]
    apply observeAt 7 (s := a7) entry.running f7
    change (a7.rip, []) = _
    rw [pc7]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f8 := fetch_site base a8 8 (by decide) entry.loaded pc8
  have h8 : step instructions[8]! a8 = a9 :=
    instruction_effect 8 a8 entry.running (fun bad => nomatch bad)
  have o8 : ObservedStep base a8 a9 (event 8) := by
    rw [← h8]
    apply observeAt 8 (s := a8) entry.running f8
    change (a8.rip, []) = _
    rw [pc8]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f9 := fetch_site base a9 9 (by decide) entry.loaded pc9
  have h9 : step instructions[9]! a9 = a10 :=
    instruction_effect 9 a9 entry.running (fun bad => nomatch bad)
  have o9 : ObservedStep base a9 a10 (event 9) := by
    rw [← h9]
    apply observeAt 9 (s := a9) entry.running f9
    change (a9.rip, []) = _
    rw [pc9]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  have f10 := fetch_site base a10 10 (by decide) entry.loaded pc10
  have h10 : step instructions[10]! a10 = a11 :=
    instruction_effect 10 a10 entry.running (fun bad => nomatch bad)
  have o10 : ObservedStep base a10 a11 (event 10) := by
    rw [← h10]
    apply observeAt 10 (s := a10) entry.running f10
    change (a10.rip, []) = _
    rw [pc10]
    simp [event, eventAt, offsets, BitVec.add_zero] <;> rfl
  refine ⟨a11, ?_, pc11, entry.running, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · exact .next o0 <| .next o1 <| .next o2 <| .next o3 <| .next o4 <| .next o5 <| .next o6 <| .next o7 <| .next o8 <| .next o9 <| .next o10 <| .done _
  · have k4 : a4.flags.zf = (inputWord s == 6#64) := compare_z _ _ _
    have k7 : a7.flags.zf = (inputWord s == 8#64) := compare_z _ _ _
    have k10 : a10.flags.zf = (inputWord s == 4#64) := compare_z _ _ _
    have projected (t : Cpu) : ((t.setReg .q .rax (if t.flags.zf then t.regs.rdx else t.regs.rax)).setRip (t.rip + 4)).regs.rax =
        (if t.flags.zf then t.regs.rdx else t.regs.rax) := by
      cases t.flags.zf <;> rfl
    have h5word : a5.regs.rax = (if inputWord s == 6#64 then 3#64 else 2#64) := by
      change _ = _
      rw [show a5.regs.rax = _ from projected a4, k4]
      rfl
    have h8word : a8.regs.rax = (if inputWord s == 8#64 then 4#64 else a5.regs.rax) := by
      rw [show a8.regs.rax = _ from projected a7, k7]
      rfl
    rw [show a11.regs.rax = _ from projected a10, k10]
    change (if inputWord s == 4#64 then 1#64 else a8.regs.rax) = resultReason s
    rw [h8word, h5word]
    simpa only [beq_iff_eq] using select_eq (inputWord s)
  · intro r kept
    cases r <;> first | rfl | simp_all

set_option maxRecDepth 8192 in
private theorem finish (base : Val) (s t : Cpu) (entry : Entry base s)
    (pc11 : t.rip = base + 47#64) (running : t.ms = none) (memory : t.mem = s.mem)
    (rounded : t.regs.rax = resultReason s) (stack : t.regs.rsp = s.regs.rsp)
    (output : t.regs.rsi = s.regs.rsi) :
    ∃ u, Retires base ([11, 12, 13].map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)) t u ∧
      u.regs.rax = 0 ∧ u.rip = s.mem.readSize .q s.regs.rsp ∧ u.regs.rsp = s.regs.rsp + 8 ∧
      u.ms = none ∧ u.mem = referenceMemory s ∧ Kept t u ∧
      ambient u = ambient t ∧ u.oracle.bits = t.oracle.bits := by
  let a11 := t
  let a12 := effect 11 a11
  let a13 := effect 12 a12
  let a14 := effect 13 a13
  let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
  have loadedBefore : ImageLoaded base t.mem := memory.symm ▸ entry.loaded
  have mem : a12.mem = referenceMemory s := by
    change t.mem.writeSize .q t.regs.rsi t.regs.rax = _
    rw [memory, output]
    exact output_memory s t.regs.rax rounded
  have loaded : ImageLoaded base a12.mem := by rw [mem]; exact writeLeavesImage base s entry _
  have ret : a13.mem.readSize .q a13.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a12.mem.readSize .q t.regs.rsp = _
    rw [mem, stack]
    exact writeLeavesReturn base s entry _
  have pc12 : a12.rip = base + 50#64 := by
    change a11.rip + 3#64 = _
    rw [pc11, BitVec.add_assoc]
    rfl
  have pc13 : a13.rip = base + 52#64 := by
    change a12.rip + 2#64 = _
    rw [pc12, BitVec.add_assoc]
    rfl
  have f11 := fetch_site base a11 11 (by decide) loadedBefore pc11
  have h11 : step instructions[11]! a11 = a12 :=
    instruction_effect 11 a11 running (fun bad => False.elim ((by decide : (11 : Nat) ≠ 13) bad))
  have o11 : ObservedStep base a11 a12 (event 11) := by
    rw [← h11]
    apply observeAt 11 (s := a11) running f11
    change (a11.rip, [(true, t.regs.rsi + 0#64 + 0#64, 8)]) = _
    rw [pc11, output]
    simp [eventAt, offsets, BitVec.add_zero] <;> rfl
  have f12 := fetch_site base a12 12 (by decide) loaded pc12
  have h12 : step instructions[12]! a12 = a13 := instruction_effect 12 a12 running (fun bad => False.elim ((by decide : (12 : Nat) ≠ 13) bad))
  have o12 : ObservedStep base a12 a13 (event 12) := by
    rw [← h12]
    apply observeAt 12 (s := a12) running f12
    change (a12.rip, []) = _
    rw [pc12]
    simp [eventAt, offsets] <;> rfl
  have f13 := fetch_site base a13 13 (by decide) loaded pc13
  have h13 : step instructions[13]! a13 = a14 := instruction_effect 13 a13 running (fun _ => ret.symm ▸ entry.returnCanonical)
  have o13 : ObservedStep base a13 a14 (event 13) := by
    rw [← h13]
    apply observeAt 13 (s := a13) running f13
    change (a13.rip, [(false, t.regs.rsp, 8)]) = _
    rw [pc13, stack]
    simp [eventAt, offsets] <;> rfl
  refine ⟨a14, ?_, rfl, ret, congrArg (· + 8) stack, running, mem, ?_, rfl, rfl⟩
  · exact .next o11 <| .next o12 <| .next o13 <| .done _
  · intro r kept
    cases r <;> first | rfl | simp_all

theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp, .rdi, .rdx] : List GPR) →
        final.regs.get r = s.regs.get r) ∧ ambient final = ambient s ∧
      final.oracle.bits = s.oracle.bits := by
  obtain ⟨mid, front, pc11, runningMid, memMid, reason, stackMid, outMid, keptMid, frameMid, bitsMid⟩ :=
    compute base s entry
  obtain ⟨final, tail, zero, pc, stack, running, mem, kept, frame, bits⟩ :=
    finish base s mid entry pc11 runningMid memMid reason stackMid outMid
  exact ⟨final, append_retires front tail, zero, pc, stack, running, mem,
    keptMid.trans kept, frame.trans frameMid, bits.trans bitsMid⟩

end Libp2p.QReason.X86_64
