import Proofs.ShellAddressX86_64Steps
import Proofs.QEventX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.QEvent.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient writeN_outside may_readN)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 22000000

private theorem observeAt {base : Val} {initial s t : Cpu} {b : Reservation} (i : Fin 20)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (validReturn : i.val = 17 ∨ i.val = 19 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (event : observation s instructions[i.val] = eventAt base initial b i.val)
    (transition : effect i s = t) :
    ObservedStep base s t (eventAt base initial b i.val) := by
  rw [← transition, ← instruction_effect i s running validReturn, ← event]
  exact .exec i running (by
    simpa only [getElem!_pos instructions i.val i.isLt] using fetch_site base s i.val i.isLt loaded pc)

private theorem image_transport {base : Val} {m n : Mem} (loaded : ImageLoaded base m)
    (same : ∀ i < image.length, n.read (base + BitVec.ofNat 64 i) = m.read (base + BitVec.ofNat 64 i)) :
    ImageLoaded base n := by
  have img : memoryImage base n = memoryImage base m := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [same i (List.mem_range.mp member)]
  unfold ImageLoaded
  rw [img]
  exact loaded


theorem observed0 (s : Cpu) :
    observation s instructions[(0 : Fin 20).val] = (s.rip, [(false, s.regs.rsi, 8)]) := by
  rw [show instructions[(0 : Fin 20).val] = ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed1 (s : Cpu) :
    observation s instructions[(1 : Fin 20).val] = (s.rip, [(false, s.regs.rsi + 8, 8)]) := by
  rw [show instructions[(1 : Fin 20).val] = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 8}), 4⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed2 (s : Cpu) :
    observation s instructions[(2 : Fin 20).val] = (s.rip, [(false, s.regs.rdi, 8)]) := by
  rw [show instructions[(2 : Fin 20).val] = ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed3 (s : Cpu) :
    observation s instructions[(3 : Fin 20).val] = (s.rip, [(false, s.regs.rdi + 16, 8)]) := by
  rw [show instructions[(3 : Fin 20).val] = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 16}), 4⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed11 (s : Cpu) :
    observation s instructions[(11 : Fin 20).val] = (s.rip, [(true, s.regs.rdi + 16, 8)]) := by
  rw [show instructions[(11 : Fin 20).val] = ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .r8), 4⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed12 (s : Cpu) :
    observation s instructions[(12 : Fin 20).val] = (s.rip, [(true, s.regs.rax + s.regs.rsi + (-8#64), 8)]) := by
  rw [show instructions[(12 : Fin 20).val] = ⟨.mov .q (.mem {base := some .rax, index := some .rsi, disp := -8}) (.imm 0), 9⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed13 (s : Cpu) :
    observation s instructions[(13 : Fin 20).val] = (s.rip, [(true, s.regs.rax, 8)]) := by
  rw [show instructions[(13 : Fin 20).val] = ⟨.mov .q (.mem {base := some .rax}) (.reg .rsi), 3⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed14 (s : Cpu) :
    observation s instructions[(14 : Fin 20).val] = (s.rip, [(true, s.regs.rax + 8, 8)]) := by
  rw [show instructions[(14 : Fin 20).val] = ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .r10), 4⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed15 (s : Cpu) :
    observation s instructions[(15 : Fin 20).val] = (s.rip, [(true, s.regs.rdx, 8)]) := by
  rw [show instructions[(15 : Fin 20).val] = ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed17 (s : Cpu) :
    observation s instructions[(17 : Fin 20).val] = (s.rip, [(false, s.regs.rsp, 8)]) := by
  rw [show instructions[(17 : Fin 20).val] = ⟨.ret, 1⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

theorem observed19 (s : Cpu) :
    observation s instructions[(19 : Fin 20).val] = (s.rip, [(false, s.regs.rsp, 8)]) := by
  rw [show instructions[(19 : Fin 20).val] = ⟨.ret, 1⟩ from rfl]
  simp [observation, YamuxHeader.X86_64.candidateDataAccess,
    YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Scale.toVal, BitVec.add_assoc]

abbrev Clobbers (r : GPR) : Prop :=
  r = .rax ∨ r = .rcx ∨ r = .rsi ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .rsp

def Exit (s f : Cpu) (q : Reservation) : Prop :=
  f.regs.rax = status q ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
  f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧ f.mem = referenceMemory s q ∧
  ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits ∧
  ∀ r : GPR, ¬ Clobbers r → f.regs.get r = s.regs.get r

private structure Tail (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.rsp = s.regs.rsp
  ambient : ambient t = ambient s
  oracle : t.oracle.bits = s.oracle.bits
  regs : ∀ r : GPR, ¬ Clobbers r → t.regs.get r = s.regs.get r

private theorem preserve (s : Cpu) (width : Size) (d r : GPR) (v : Val) (apart : r ≠ d) :
    (s.setReg width d v).regs.get r = s.regs.get r := by
  cases r <;> cases d <;> simp_all [Cpu.setReg, Regs.get, Regs.set]

private theorem writeFrame {s t : Cpu} (frame : Tail s t) (d : GPR) (v : Val)
    (width : Size) (advance : Val) (clobber : Clobbers d) (stack : GPR.rsp ≠ d) :
    Tail s ((t.setReg width d v).setRip (t.rip + advance)) := by
  refine ⟨frame.live, ?_, frame.ambient, frame.oracle, ?_⟩
  · exact (preserve t width d .rsp v stack).trans frame.stack
  · intro r keep
    exact (preserve t width d r v (fun hit => keep (hit.symm ▸ clobber))).trans (frame.regs r keep)

private theorem byteInState (s : Cpu) (off i : Nat) :
    stateAddr s off + BitVec.ofNat 64 i = stateAddr s (off + i) := by
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem keepsSeparate {p code : Val} {n m : Nat} (away : SpanApart p n code m)
    (off : Nat) (fits : off + 8 ≤ n) :
    SpanApart (p + BitVec.ofNat 64 off) 8 code m := by
  intro i j hit
  apply away ⟨off + i.val, by omega⟩ j
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using hit

private theorem keepImage {base : Val} {m : Mem} (loaded : ImageLoaded base m)
    (p v : Val) (away : SpanApart p 8 base image.length) :
    ImageLoaded base (m.writeSize .q p v) := by
  apply image_transport loaded
  intro j hj
  apply writeN_outside
  intro i hi
  exact (away ⟨i, hi⟩ ⟨j, hj⟩).symm

private theorem keepStack (m : Mem) (stack p v : Val) (away : SpanApart p 8 stack 8) :
    (m.writeSize .q p v).readSize .q stack = m.readSize .q stack := by
  apply may_readN
  intro j hj
  apply writeN_outside
  intro i hi
  exact (away ⟨i, hi⟩ ⟨j, hj⟩).symm

private theorem lastAddress (s : Cpu) (q : Reservation) (valid : q.Layout) :
    appendAddress s q + q.request.size + (-8#64) = stateAddr s q.last := by
  unfold appendAddress stateAddr
  rw [q.last_word valid, BitVec.sub_eq_add_neg]
  simp only [BitVec.add_assoc]

private theorem kindAddress (s : Cpu) (q : Reservation) :
    appendAddress s q + 8#64 = stateAddr s (q.offset + 8) := by
  simpa using byteInState s q.offset 8

private theorem belowRoom (q : Reservation) (valid : q.Layout) (flags : Flags) :
    Cc.eval .b (Flags.sub .q (q.header.size - 24#64 - q.header.count) q.request.size flags) =
      !decide q.enough := by
  rw [ShellSize.X86_64.condition_below, q.room_toNat valid]
  by_cases h : q.enough
  · have notBelow := Nat.not_lt.mpr h
    simp [h, notBelow]
  · have below : q.header.size.toNat - QRoom.headerBytes - q.header.count.toNat < q.request.size.toNat :=
      Nat.lt_of_not_ge h
    simp [h, below]

theorem executes (base : Val) (s : Cpu) (q : Reservation) (entry : Entry base s q) :
    ∃ f, Retires base (callTrace base s q) s f ∧ Exit s f q := by
  let a0 := s
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have frame0 : Tail s a0 := ⟨entry.running, rfl, rfl, rfl, fun _ _ => rfl⟩
  have code0 : ImageLoaded base a0.mem := entry.loaded
  have mem0 : a0.mem = s.mem := rfl
  have stack0 : a0.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := rfl
  have query0 : a0.regs.rsi = inputAddr s := rfl
  have out0 : a0.regs.rdx = outputAddr s := rfl
  have state0 : a0.regs.rdi = s.regs.rdi := rfl
  let a1 := (a0.setReg .q .r10 q.request.kind).setRip (a0.rip + 3)
  have frame1 : Tail s a1 := writeFrame frame0 .r10 (q.request.kind) .q 3 (by decide) (by decide)
  have code1 : ImageLoaded base a1.mem := code0
  have stack1 : a1.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack0
  have mem1 : a1.mem = s.mem := mem0
  have query1 : a1.regs.rsi = inputAddr s := (preserve (a0) .q .r10 .rsi (q.request.kind) (by decide)).trans query0
  have out1 : a1.regs.rdx = outputAddr s := (preserve (a0) .q .r10 .rdx (q.request.kind) (by decide)).trans out0
  have state1 : a1.regs.rdi = s.regs.rdi := (preserve (a0) .q .r10 .rdi (q.request.kind) (by decide)).trans state0
  have kind1 : a1.regs.r10 = q.request.kind := rfl
  have pc1 : a1.rip = base + 3#64  := by change a0.rip + 3#64 = _; rw [pc0, BitVec.add_assoc]; rfl
  have o0 := observeAt 0 (initial := s) (b := q) (s := a0) (t := a1)
    code0 frame0.live pc0 (fun h => nomatch h) (by rw [observed0]; change (a0.rip, [(false, a0.regs.rsi, 8)]) = (base + 0#64, _); rw [pc0, query0] <;> simp [eventAt, offsets, stateAddr]) (by change (a0.setReg .q .r10 (a0.mem.readSize .q (a0.regs.rsi))).setRip (a0.rip + 3) = _; rw [query0, mem0]; exact congrArg (fun x => (a0.setReg .q .r10 x).setRip (a0.rip + 3)) (by simpa only [stateAddr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using entry.kindWord))
  let a2 := (a1.setReg .q .rsi q.request.size).setRip (a1.rip + 4)
  have frame2 : Tail s a2 := writeFrame frame1 .rsi (q.request.size) .q 4 (by decide) (by decide)
  have code2 : ImageLoaded base a2.mem := code1
  have stack2 : a2.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack1
  have mem2 : a2.mem = s.mem := mem1
  have query2 : a2.regs.rsi = q.request.size := rfl
  have out2 : a2.regs.rdx = outputAddr s := (preserve (a1) .q .rsi .rdx (q.request.size) (by decide)).trans out1
  have state2 : a2.regs.rdi = s.regs.rdi := (preserve (a1) .q .rsi .rdi (q.request.size) (by decide)).trans state1
  have kind2 : a2.regs.r10 = q.request.kind := (preserve (a1) .q .rsi .r10 (q.request.size) (by decide)).trans kind1
  have pc2 : a2.rip = base + 7#64  := by change a1.rip + 4#64 = _; rw [pc1, BitVec.add_assoc]; rfl
  have o1 := observeAt 1 (initial := s) (b := q) (s := a1) (t := a2)
    code1 frame1.live pc1 (fun h => nomatch h) (by rw [observed1]; change (a1.rip, [(false, a1.regs.rsi + 8, 8)]) = (base + 3#64, _); rw [pc1, query1] <;> simp [eventAt, offsets, stateAddr]) (by change (a1.setReg .q .rsi (a1.mem.readSize .q (a1.regs.rsi + 8))).setRip (a1.rip + 4) = _; rw [query1, mem1]; exact congrArg (fun x => (a1.setReg .q .rsi x).setRip (a1.rip + 4)) (by simpa only [stateAddr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using entry.requestWord))
  clear_value a1
  let a3 := (a2.setReg .q .rcx q.header.size).setRip (a2.rip + 3)
  have frame3 : Tail s a3 := writeFrame frame2 .rcx (q.header.size) .q 3 (by decide) (by decide)
  have code3 : ImageLoaded base a3.mem := code2
  have stack3 : a3.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack2
  have mem3 : a3.mem = s.mem := mem2
  have query3 : a3.regs.rsi = q.request.size := (preserve (a2) .q .rcx .rsi (q.header.size) (by decide)).trans query2
  have out3 : a3.regs.rdx = outputAddr s := (preserve (a2) .q .rcx .rdx (q.header.size) (by decide)).trans out2
  have state3 : a3.regs.rdi = s.regs.rdi := (preserve (a2) .q .rcx .rdi (q.header.size) (by decide)).trans state2
  have kind3 : a3.regs.r10 = q.request.kind := (preserve (a2) .q .rcx .r10 (q.header.size) (by decide)).trans kind2
  have c3 : a3.regs.rcx = q.header.size := rfl
  have pc3 : a3.rip = base + 10#64  := by change a2.rip + 3#64 = _; rw [pc2, BitVec.add_assoc]; rfl
  have o2 := observeAt 2 (initial := s) (b := q) (s := a2) (t := a3)
    code2 frame2.live pc2 (fun h => nomatch h) (by rw [observed2]; change (a2.rip, [(false, a2.regs.rdi, 8)]) = (base + 7#64, _); rw [pc2, state2] <;> simp [eventAt, offsets, stateAddr]) (by change (a2.setReg .q .rcx (a2.mem.readSize .q (a2.regs.rdi))).setRip (a2.rip + 3) = _; rw [state2, mem2]; exact congrArg (fun x => (a2.setReg .q .rcx x).setRip (a2.rip + 3)) (by simpa only [stateAddr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using entry.sizeWord))
  clear_value a2
  let a4 := (a3.setReg .q .r8 q.header.count).setRip (a3.rip + 4)
  have frame4 : Tail s a4 := writeFrame frame3 .r8 (q.header.count) .q 4 (by decide) (by decide)
  have code4 : ImageLoaded base a4.mem := code3
  have stack4 : a4.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack3
  have mem4 : a4.mem = s.mem := mem3
  have query4 : a4.regs.rsi = q.request.size := (preserve (a3) .q .r8 .rsi (q.header.count) (by decide)).trans query3
  have out4 : a4.regs.rdx = outputAddr s := (preserve (a3) .q .r8 .rdx (q.header.count) (by decide)).trans out3
  have state4 : a4.regs.rdi = s.regs.rdi := (preserve (a3) .q .r8 .rdi (q.header.count) (by decide)).trans state3
  have kind4 : a4.regs.r10 = q.request.kind := (preserve (a3) .q .r8 .r10 (q.header.count) (by decide)).trans kind3
  have c4 : a4.regs.rcx = q.header.size := (preserve (a3) .q .r8 .rcx (q.header.count) (by decide)).trans c3
  have count4 : a4.regs.r8 = q.header.count := rfl
  have pc4 : a4.rip = base + 14#64  := by change a3.rip + 4#64 = _; rw [pc3, BitVec.add_assoc]; rfl
  have o3 := observeAt 3 (initial := s) (b := q) (s := a3) (t := a4)
    code3 frame3.live pc3 (fun h => nomatch h) (by rw [observed3]; change (a3.rip, [(false, a3.regs.rdi + 16, 8)]) = (base + 10#64, _); rw [pc3, state3] <;> simp [eventAt, offsets, stateAddr]) (by change (a3.setReg .q .r8 (a3.mem.readSize .q (a3.regs.rdi + 16))).setRip (a3.rip + 4) = _; rw [state3, mem3]; exact congrArg (fun x => (a3.setReg .q .r8 x).setRip (a3.rip + 4)) (by simpa only [stateAddr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using entry.countWord))
  clear_value a3
  let a5 := ((a4.setFlags (Flags.sub .q (q.header.size) (24#64) a4.flags)).setReg .q .rcx (q.header.size - 24#64)).setRip (a4.rip + 4)
  have flagFrame4 : Tail s (a4.setFlags (Flags.sub .q (q.header.size) (24#64) a4.flags)) := ⟨frame4.live, frame4.stack, frame4.ambient, frame4.oracle, frame4.regs⟩
  have frame5 : Tail s a5 := writeFrame flagFrame4 .rcx (q.header.size - 24#64) .q 4 (by decide) (by decide)
  have code5 : ImageLoaded base a5.mem := code4
  have stack5 : a5.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack4
  have mem5 : a5.mem = s.mem := mem4
  have query5 : a5.regs.rsi = q.request.size := (preserve (a4.setFlags (Flags.sub .q (q.header.size) (24#64) a4.flags)) .q .rcx .rsi (q.header.size - 24#64) (by decide)).trans query4
  have out5 : a5.regs.rdx = outputAddr s := (preserve (a4.setFlags (Flags.sub .q (q.header.size) (24#64) a4.flags)) .q .rcx .rdx (q.header.size - 24#64) (by decide)).trans out4
  have state5 : a5.regs.rdi = s.regs.rdi := (preserve (a4.setFlags (Flags.sub .q (q.header.size) (24#64) a4.flags)) .q .rcx .rdi (q.header.size - 24#64) (by decide)).trans state4
  have kind5 : a5.regs.r10 = q.request.kind := (preserve (a4.setFlags (Flags.sub .q (q.header.size) (24#64) a4.flags)) .q .rcx .r10 (q.header.size - 24#64) (by decide)).trans kind4
  have c5 : a5.regs.rcx = q.header.size - 24#64 := rfl
  have count5 : a5.regs.r8 = q.header.count := (preserve (a4.setFlags (Flags.sub .q (q.header.size) (24#64) a4.flags)) .q .rcx .r8 (q.header.size - 24#64) (by decide)).trans count4
  have pc5 : a5.rip = base + 18#64  := by change a4.rip + 4#64 = _; rw [pc4, BitVec.add_assoc]; rfl
  have o4 := observeAt 4 (initial := s) (b := q) (s := a4) (t := a5)
    code4 frame4.live pc4 (fun h => nomatch h) (by change (a4.rip, ([] : List Access)) = (base + 14#64, []); rw [pc4]) (by change subtract a4 (24#64) 4 = _; unfold subtract; rw [c4])
  clear_value a4
  let a6 := ((a5.setFlags (Flags.sub .q (q.header.size - 24#64) (q.header.count) a5.flags)).setReg .q .rcx (q.header.size - 24#64 - q.header.count)).setRip (a5.rip + 3)
  have flagFrame5 : Tail s (a5.setFlags (Flags.sub .q (q.header.size - 24#64) (q.header.count) a5.flags)) := ⟨frame5.live, frame5.stack, frame5.ambient, frame5.oracle, frame5.regs⟩
  have frame6 : Tail s a6 := writeFrame flagFrame5 .rcx (q.header.size - 24#64 - q.header.count) .q 3 (by decide) (by decide)
  have code6 : ImageLoaded base a6.mem := code5
  have stack6 : a6.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack5
  have mem6 : a6.mem = s.mem := mem5
  have query6 : a6.regs.rsi = q.request.size := (preserve (a5.setFlags (Flags.sub .q (q.header.size - 24#64) (q.header.count) a5.flags)) .q .rcx .rsi (q.header.size - 24#64 - q.header.count) (by decide)).trans query5
  have out6 : a6.regs.rdx = outputAddr s := (preserve (a5.setFlags (Flags.sub .q (q.header.size - 24#64) (q.header.count) a5.flags)) .q .rcx .rdx (q.header.size - 24#64 - q.header.count) (by decide)).trans out5
  have state6 : a6.regs.rdi = s.regs.rdi := (preserve (a5.setFlags (Flags.sub .q (q.header.size - 24#64) (q.header.count) a5.flags)) .q .rcx .rdi (q.header.size - 24#64 - q.header.count) (by decide)).trans state5
  have kind6 : a6.regs.r10 = q.request.kind := (preserve (a5.setFlags (Flags.sub .q (q.header.size - 24#64) (q.header.count) a5.flags)) .q .rcx .r10 (q.header.size - 24#64 - q.header.count) (by decide)).trans kind5
  have c6 : a6.regs.rcx = q.header.size - 24#64 - q.header.count := rfl
  have count6 : a6.regs.r8 = q.header.count := (preserve (a5.setFlags (Flags.sub .q (q.header.size - 24#64) (q.header.count) a5.flags)) .q .rcx .r8 (q.header.size - 24#64 - q.header.count) (by decide)).trans count5
  have pc6 : a6.rip = base + 21#64  := by change a5.rip + 3#64 = _; rw [pc5, BitVec.add_assoc]; rfl
  have o5 := observeAt 5 (initial := s) (b := q) (s := a5) (t := a6)
    code5 frame5.live pc5 (fun h => nomatch h) (by change (a5.rip, ([] : List Access)) = (base + 18#64, []); rw [pc5]) (by change subtract a5 (a5.regs.r8) 3 = _; unfold subtract; rw [c5, count5])
  clear_value a5
  let a7 := (a6.setFlags (Flags.sub .q (q.header.size - 24#64 - q.header.count) q.request.size a6.flags)).setRip (a6.rip + 3)
  have frame7 : Tail s a7 := ⟨frame6.live, frame6.stack, frame6.ambient, frame6.oracle, frame6.regs⟩
  have code7 : ImageLoaded base a7.mem := code6
  have stack7 : a7.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack6
  have mem7 : a7.mem = s.mem := mem6
  have query7 : a7.regs.rsi = q.request.size := query6
  have out7 : a7.regs.rdx = outputAddr s := out6
  have state7 : a7.regs.rdi = s.regs.rdi := state6
  have kind7 : a7.regs.r10 = q.request.kind := kind6
  have c7 : a7.regs.rcx = q.header.size - 24#64 - q.header.count := c6
  have count7 : a7.regs.r8 = q.header.count := count6
  have pc7 : a7.rip = base + 24#64  := by change a6.rip + 3#64 = _; rw [pc6, BitVec.add_assoc]; rfl
  have branch7 : Cc.eval .b a7.flags = !decide q.enough := belowRoom q entry.layout a6.flags
  have o6 := observeAt 6 (initial := s) (b := q) (s := a6) (t := a7)
    code6 frame6.live pc6 (fun h => nomatch h) (by change (a6.rip, ([] : List Access)) = (base + 21#64, []); rw [pc6]) (by change (a6.setFlags (Flags.sub .q a6.regs.rcx a6.regs.rsi a6.flags)).setRip (a6.rip + 3) = _; rw [c6, query6])
  clear_value a6
  by_cases fits : q.enough
  ·
    let a8 := a7.setRip (a7.rip + 2)
    have frame8 : Tail s a8 := ⟨frame7.live, frame7.stack, frame7.ambient, frame7.oracle, frame7.regs⟩
    have code8 : ImageLoaded base a8.mem := code7
    have stack8 : a8.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack7
    have mem8 : a8.mem = s.mem := mem7
    have query8 : a8.regs.rsi = q.request.size := query7
    have out8 : a8.regs.rdx = outputAddr s := out7
    have state8 : a8.regs.rdi = s.regs.rdi := state7
    have kind8 : a8.regs.r10 = q.request.kind := kind7
    have c8 : a8.regs.rcx = q.header.size - 24#64 - q.header.count := c7
    have count8 : a8.regs.r8 = q.header.count := count7
    have pc8 : a8.rip = base + 26#64  := by change a7.rip + 2#64 = _; rw [pc7, BitVec.add_assoc]; rfl
    have o7 := observeAt 7 (initial := s) (b := q) (s := a7) (t := a8)
      code7 frame7.live pc7 (fun h => nomatch h) (by change (a7.rip, ([] : List Access)) = (base + 24#64, []); rw [pc7]) (by simp only [effect, show (7 : Fin 20).val = 7 from rfl, branch7, show decide q.enough = true from decide_eq_true fits, Bool.not_true, Bool.false_eq_true, if_false]; rfl)
    clear_value a7
    let a9 := (a8.setReg .q .r9 (BitVec.ofNat 64 q.offset)).setRip (a8.rip + 4)
    have frame9 : Tail s a9 := writeFrame frame8 .r9 (BitVec.ofNat 64 q.offset) .q 4 (by decide) (by decide)
    have code9 : ImageLoaded base a9.mem := code8
    have stack9 : a9.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack8
    have mem9 : a9.mem = s.mem := mem8
    have query9 : a9.regs.rsi = q.request.size := (preserve (a8) .q .r9 .rsi (BitVec.ofNat 64 q.offset) (by decide)).trans query8
    have out9 : a9.regs.rdx = outputAddr s := (preserve (a8) .q .r9 .rdx (BitVec.ofNat 64 q.offset) (by decide)).trans out8
    have state9 : a9.regs.rdi = s.regs.rdi := (preserve (a8) .q .r9 .rdi (BitVec.ofNat 64 q.offset) (by decide)).trans state8
    have kind9 : a9.regs.r10 = q.request.kind := (preserve (a8) .q .r9 .r10 (BitVec.ofNat 64 q.offset) (by decide)).trans kind8
    have c9 : a9.regs.rcx = q.header.size - 24#64 - q.header.count := (preserve (a8) .q .r9 .rcx (BitVec.ofNat 64 q.offset) (by decide)).trans c8
    have count9 : a9.regs.r8 = q.header.count := (preserve (a8) .q .r9 .r8 (BitVec.ofNat 64 q.offset) (by decide)).trans count8
    have offset9 : a9.regs.r9 = BitVec.ofNat 64 q.offset := rfl
    have pc9 : a9.rip = base + 30#64  := by change a8.rip + 4#64 = _; rw [pc8, BitVec.add_assoc]; rfl
    have o8 := observeAt 8 (initial := s) (b := q) (s := a8) (t := a9)
      code8 frame8.live pc8 (fun h => nomatch h) (by change (a8.rip, ([] : List Access)) = (base + 26#64, []); rw [pc8]) (by change (a8.setReg .q .r9 (a8.regs.r8 + 24)).setRip (a8.rip + 4) = _; rw [count8, show q.header.count + (24 : Val) = BitVec.ofNat 64 q.offset from q.offset_word.symm] <;> rfl)
    clear_value a8
    let a10 := (a9.setReg .q .rax (appendAddress s q)).setRip (a9.rip + 4)
    have frame10 : Tail s a10 := writeFrame frame9 .rax (appendAddress s q) .q 4 (by decide) (by decide)
    have code10 : ImageLoaded base a10.mem := code9
    have stack10 : a10.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack9
    have mem10 : a10.mem = s.mem := mem9
    have query10 : a10.regs.rsi = q.request.size := (preserve (a9) .q .rax .rsi (appendAddress s q) (by decide)).trans query9
    have out10 : a10.regs.rdx = outputAddr s := (preserve (a9) .q .rax .rdx (appendAddress s q) (by decide)).trans out9
    have state10 : a10.regs.rdi = s.regs.rdi := (preserve (a9) .q .rax .rdi (appendAddress s q) (by decide)).trans state9
    have kind10 : a10.regs.r10 = q.request.kind := (preserve (a9) .q .rax .r10 (appendAddress s q) (by decide)).trans kind9
    have c10 : a10.regs.rcx = q.header.size - 24#64 - q.header.count := (preserve (a9) .q .rax .rcx (appendAddress s q) (by decide)).trans c9
    have count10 : a10.regs.r8 = q.header.count := (preserve (a9) .q .rax .r8 (appendAddress s q) (by decide)).trans count9
    have offset10 : a10.regs.r9 = BitVec.ofNat 64 q.offset := (preserve (a9) .q .rax .r9 (appendAddress s q) (by decide)).trans offset9
    have regA10 : a10.regs.rax = appendAddress s q := rfl
    have pc10 : a10.rip = base + 34#64  := by change a9.rip + 4#64 = _; rw [pc9, BitVec.add_assoc]; rfl
    have o9 := observeAt 9 (initial := s) (b := q) (s := a9) (t := a10)
      code9 frame9.live pc9 (fun h => nomatch h) (by change (a9.rip, ([] : List Access)) = (base + 30#64, []); rw [pc9]) (by change (a9.setReg .q .rax (a9.regs.rdi + a9.regs.r9)).setRip (a9.rip + 4) = _; rw [state9, offset9] <;> rfl)
    clear_value a9
    let a11 := ((a10.setFlags (Flags.add .q q.header.count q.request.size a10.flags)).setReg .q .r8 (BitVec.ofNat 64 q.newCount)).setRip (a10.rip + 3)
    have flagFrame10 : Tail s (a10.setFlags (Flags.add .q q.header.count q.request.size a10.flags)) := ⟨frame10.live, frame10.stack, frame10.ambient, frame10.oracle, frame10.regs⟩
    have frame11 : Tail s a11 := writeFrame flagFrame10 .r8 (BitVec.ofNat 64 q.newCount) .q 3 (by decide) (by decide)
    have code11 : ImageLoaded base a11.mem := code10
    have stack11 : a11.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack10
    have mem11 : a11.mem = s.mem := mem10
    have query11 : a11.regs.rsi = q.request.size := (preserve (a10.setFlags (Flags.add .q q.header.count q.request.size a10.flags)) .q .r8 .rsi (BitVec.ofNat 64 q.newCount) (by decide)).trans query10
    have out11 : a11.regs.rdx = outputAddr s := (preserve (a10.setFlags (Flags.add .q q.header.count q.request.size a10.flags)) .q .r8 .rdx (BitVec.ofNat 64 q.newCount) (by decide)).trans out10
    have state11 : a11.regs.rdi = s.regs.rdi := (preserve (a10.setFlags (Flags.add .q q.header.count q.request.size a10.flags)) .q .r8 .rdi (BitVec.ofNat 64 q.newCount) (by decide)).trans state10
    have kind11 : a11.regs.r10 = q.request.kind := (preserve (a10.setFlags (Flags.add .q q.header.count q.request.size a10.flags)) .q .r8 .r10 (BitVec.ofNat 64 q.newCount) (by decide)).trans kind10
    have c11 : a11.regs.rcx = q.header.size - 24#64 - q.header.count := (preserve (a10.setFlags (Flags.add .q q.header.count q.request.size a10.flags)) .q .r8 .rcx (BitVec.ofNat 64 q.newCount) (by decide)).trans c10
    have count11 : a11.regs.r8 = BitVec.ofNat 64 q.newCount := rfl
    have offset11 : a11.regs.r9 = BitVec.ofNat 64 q.offset := (preserve (a10.setFlags (Flags.add .q q.header.count q.request.size a10.flags)) .q .r8 .r9 (BitVec.ofNat 64 q.newCount) (by decide)).trans offset10
    have regA11 : a11.regs.rax = appendAddress s q := (preserve (a10.setFlags (Flags.add .q q.header.count q.request.size a10.flags)) .q .r8 .rax (BitVec.ofNat 64 q.newCount) (by decide)).trans regA10
    have pc11 : a11.rip = base + 37#64  := by change a10.rip + 3#64 = _; rw [pc10, BitVec.add_assoc]; rfl
    have o10 := observeAt 10 (initial := s) (b := q) (s := a10) (t := a11)
      code10 frame10.live pc10 (fun h => nomatch h) (by change (a10.rip, ([] : List Access)) = (base + 34#64, []); rw [pc10]) (by change ((a10.setFlags (Flags.add .q a10.regs.r8 a10.regs.rsi a10.flags)).setReg .q .r8 (a10.regs.r8 + a10.regs.rsi)).setRip (a10.rip + 3) = _; rw [count10, query10, ← q.count_word] <;> rfl)
    clear_value a10
    have geometry := q.bounds entry.layout fits
    have countFits : 16 + 8 ≤ q.header.size.toNat := by have h := entry.layout.1.2.1; unfold QRoom.headerBytes at h; omega
    have lastFits := geometry.2.2.2.2.2.1
    have sizeFits := geometry.2.2.2.2.2.2.1
    have kindFits : q.offset + 8 + 8 ≤ q.header.size.toNat := by have h := geometry.2.2.2.2.2.2.2; omega
    let a12 := store a11 (stateAddr s 16) (BitVec.ofNat 64 q.newCount) 4
    have frame12 : Tail s a12 := ⟨frame11.live, frame11.stack, frame11.ambient, frame11.oracle, frame11.regs⟩
    have code12 : ImageLoaded base a12.mem := keepImage code11 (stateAddr s 16) (BitVec.ofNat 64 q.newCount) (keepsSeparate entry.stateCode 16 countFits)
    have stack12 : a12.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := (keepStack a11.mem s.regs.rsp (stateAddr s 16) (BitVec.ofNat 64 q.newCount) (keepsSeparate entry.stateStack 16 countFits)).trans stack11
    have mem12 : a12.mem = (s.mem).writeSize .q (stateAddr s 16) (BitVec.ofNat 64 q.newCount) := by change a11.mem.writeSize .q _ _ = _; rw [mem11]
    have query12 : a12.regs.rsi = q.request.size := query11
    have out12 : a12.regs.rdx = outputAddr s := out11
    have state12 : a12.regs.rdi = s.regs.rdi := state11
    have kind12 : a12.regs.r10 = q.request.kind := kind11
    have c12 : a12.regs.rcx = q.header.size - 24#64 - q.header.count := c11
    have count12 : a12.regs.r8 = BitVec.ofNat 64 q.newCount := count11
    have offset12 : a12.regs.r9 = BitVec.ofNat 64 q.offset := offset11
    have regA12 : a12.regs.rax = appendAddress s q := regA11
    have pc12 : a12.rip = base + 41#64  := by change a11.rip + 4#64 = _; rw [pc11, BitVec.add_assoc]; rfl
    have o11 := observeAt 11 (initial := s) (b := q) (s := a11) (t := a12)
      code11 frame11.live pc11 (fun h => nomatch h) (by rw [observed11]; change (a11.rip, [(true, a11.regs.rdi + 16, 8)]) = (base + 37#64, _); rw [pc11, state11] <;> simp [eventAt, offsets, stateAddr]) (by change store a11 (a11.regs.rdi + 16) (a11.regs.r8) 4 = _; rw [state11, count11] <;> rfl)
    clear_value a11
    let a13 := store a12 (stateAddr s q.last) (0) 9
    have frame13 : Tail s a13 := ⟨frame12.live, frame12.stack, frame12.ambient, frame12.oracle, frame12.regs⟩
    have code13 : ImageLoaded base a13.mem := keepImage code12 (stateAddr s q.last) (0) (keepsSeparate entry.stateCode q.last lastFits)
    have stack13 : a13.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := (keepStack a12.mem s.regs.rsp (stateAddr s q.last) (0) (keepsSeparate entry.stateStack q.last lastFits)).trans stack12
    have mem13 : a13.mem = ((s.mem).writeSize .q (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).writeSize .q (stateAddr s q.last) (0) := by change a12.mem.writeSize .q _ _ = _; rw [mem12]
    have query13 : a13.regs.rsi = q.request.size := query12
    have out13 : a13.regs.rdx = outputAddr s := out12
    have state13 : a13.regs.rdi = s.regs.rdi := state12
    have kind13 : a13.regs.r10 = q.request.kind := kind12
    have c13 : a13.regs.rcx = q.header.size - 24#64 - q.header.count := c12
    have count13 : a13.regs.r8 = BitVec.ofNat 64 q.newCount := count12
    have offset13 : a13.regs.r9 = BitVec.ofNat 64 q.offset := offset12
    have regA13 : a13.regs.rax = appendAddress s q := regA12
    have pc13 : a13.rip = base + 50#64  := by change a12.rip + 9#64 = _; rw [pc12, BitVec.add_assoc]; rfl
    have o12 := observeAt 12 (initial := s) (b := q) (s := a12) (t := a13)
      code12 frame12.live pc12 (fun h => nomatch h) (by rw [observed12]; change (a12.rip, [(true, a12.regs.rax + a12.regs.rsi + (-8#64), 8)]) = (base + 41#64, _); rw [pc12, regA12, query12, lastAddress s q entry.layout] <;> simp [eventAt, offsets, stateAddr]) (by change store a12 (a12.regs.rax + a12.regs.rsi + (-8#64)) (0) 9 = _; rw [regA12, query12, lastAddress s q entry.layout] <;> rfl)
    clear_value a12
    let a14 := store a13 (appendAddress s q) (q.request.size) 3
    have frame14 : Tail s a14 := ⟨frame13.live, frame13.stack, frame13.ambient, frame13.oracle, frame13.regs⟩
    have code14 : ImageLoaded base a14.mem := keepImage code13 (appendAddress s q) (q.request.size) (keepsSeparate entry.stateCode q.offset sizeFits)
    have stack14 : a14.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := (keepStack a13.mem s.regs.rsp (appendAddress s q) (q.request.size) (keepsSeparate entry.stateStack q.offset sizeFits)).trans stack13
    have mem14 : a14.mem = (((s.mem).writeSize .q (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).writeSize .q (stateAddr s q.last) (0)).writeSize .q (appendAddress s q) (q.request.size) := by change a13.mem.writeSize .q _ _ = _; rw [mem13]
    have query14 : a14.regs.rsi = q.request.size := query13
    have out14 : a14.regs.rdx = outputAddr s := out13
    have state14 : a14.regs.rdi = s.regs.rdi := state13
    have kind14 : a14.regs.r10 = q.request.kind := kind13
    have c14 : a14.regs.rcx = q.header.size - 24#64 - q.header.count := c13
    have count14 : a14.regs.r8 = BitVec.ofNat 64 q.newCount := count13
    have offset14 : a14.regs.r9 = BitVec.ofNat 64 q.offset := offset13
    have regA14 : a14.regs.rax = appendAddress s q := regA13
    have pc14 : a14.rip = base + 53#64  := by change a13.rip + 3#64 = _; rw [pc13, BitVec.add_assoc]; rfl
    have o13 := observeAt 13 (initial := s) (b := q) (s := a13) (t := a14)
      code13 frame13.live pc13 (fun h => nomatch h) (by rw [observed13]; change (a13.rip, [(true, a13.regs.rax, 8)]) = (base + 50#64, _); rw [pc13, regA13] <;> simp [eventAt, offsets, stateAddr]) (by change store a13 (a13.regs.rax) (a13.regs.rsi) 3 = _; rw [regA13, query13] <;> rfl)
    clear_value a13
    let a15 := store a14 (stateAddr s (q.offset + 8)) (q.request.kind) 4
    have frame15 : Tail s a15 := ⟨frame14.live, frame14.stack, frame14.ambient, frame14.oracle, frame14.regs⟩
    have code15 : ImageLoaded base a15.mem := keepImage code14 (stateAddr s (q.offset + 8)) (q.request.kind) (keepsSeparate entry.stateCode (q.offset + 8) kindFits)
    have stack15 : a15.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := (keepStack a14.mem s.regs.rsp (stateAddr s (q.offset + 8)) (q.request.kind) (keepsSeparate entry.stateStack (q.offset + 8) kindFits)).trans stack14
    have mem15 : a15.mem = ((((s.mem).writeSize .q (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).writeSize .q (stateAddr s q.last) (0)).writeSize .q (appendAddress s q) (q.request.size)).writeSize .q (stateAddr s (q.offset + 8)) (q.request.kind) := by change a14.mem.writeSize .q _ _ = _; rw [mem14]
    have query15 : a15.regs.rsi = q.request.size := query14
    have out15 : a15.regs.rdx = outputAddr s := out14
    have state15 : a15.regs.rdi = s.regs.rdi := state14
    have kind15 : a15.regs.r10 = q.request.kind := kind14
    have c15 : a15.regs.rcx = q.header.size - 24#64 - q.header.count := c14
    have count15 : a15.regs.r8 = BitVec.ofNat 64 q.newCount := count14
    have offset15 : a15.regs.r9 = BitVec.ofNat 64 q.offset := offset14
    have regA15 : a15.regs.rax = appendAddress s q := regA14
    have pc15 : a15.rip = base + 57#64  := by change a14.rip + 4#64 = _; rw [pc14, BitVec.add_assoc]; rfl
    have o14 := observeAt 14 (initial := s) (b := q) (s := a14) (t := a15)
      code14 frame14.live pc14 (fun h => nomatch h) (by rw [observed14]; change (a14.rip, [(true, a14.regs.rax + 8#64, 8)]) = (base + 53#64, _); rw [pc14, regA14, kindAddress s q] <;> simp [eventAt, offsets, stateAddr]) (by change store a14 (a14.regs.rax + 8#64) (a14.regs.r10) 4 = _; rw [regA14, kindAddress s q, kind14] <;> rfl)
    clear_value a14
    let a16 := store a15 (outputAddr s) (BitVec.ofNat 64 q.offset) 3
    have frame16 : Tail s a16 := ⟨frame15.live, frame15.stack, frame15.ambient, frame15.oracle, frame15.regs⟩
    have code16 : ImageLoaded base a16.mem := keepImage code15 (outputAddr s) (BitVec.ofNat 64 q.offset) entry.outputCode
    have stack16 : a16.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := (keepStack a15.mem s.regs.rsp (outputAddr s) (BitVec.ofNat 64 q.offset) entry.outputStack).trans stack15
    have mem16 : a16.mem = (((((s.mem).writeSize .q (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).writeSize .q (stateAddr s q.last) (0)).writeSize .q (appendAddress s q) (q.request.size)).writeSize .q (stateAddr s (q.offset + 8)) (q.request.kind)).writeSize .q (outputAddr s) (BitVec.ofNat 64 q.offset) := by change a15.mem.writeSize .q _ _ = _; rw [mem15]
    have query16 : a16.regs.rsi = q.request.size := query15
    have out16 : a16.regs.rdx = outputAddr s := out15
    have state16 : a16.regs.rdi = s.regs.rdi := state15
    have kind16 : a16.regs.r10 = q.request.kind := kind15
    have c16 : a16.regs.rcx = q.header.size - 24#64 - q.header.count := c15
    have count16 : a16.regs.r8 = BitVec.ofNat 64 q.newCount := count15
    have offset16 : a16.regs.r9 = BitVec.ofNat 64 q.offset := offset15
    have regA16 : a16.regs.rax = appendAddress s q := regA15
    have pc16 : a16.rip = base + 60#64  := by change a15.rip + 3#64 = _; rw [pc15, BitVec.add_assoc]; rfl
    have o15 := observeAt 15 (initial := s) (b := q) (s := a15) (t := a16)
      code15 frame15.live pc15 (fun h => nomatch h) (by rw [observed15]; change (a15.rip, [(true, a15.regs.rdx, 8)]) = (base + 57#64, _); rw [pc15, out15] <;> simp [eventAt, offsets, stateAddr]) (by change store a15 (a15.regs.rdx) (a15.regs.r9) 3 = _; rw [out15, offset15] <;> rfl)
    clear_value a15
    let a17 := cleared a16
    have frame17 : Tail s a17 := by
      refine ⟨frame16.live, frame16.stack, frame16.ambient, frame16.oracle, ?_⟩
      intro r keep
      exact (preserve (a16.undefBit.2.setFlags (Flags.logic .d 0 a16.undefBit.1 a16.flags)) .d .rax r 0 (fun hit => keep (hit ▸ by decide))).trans (frame16.regs r keep)
    have code17 : ImageLoaded base a17.mem := code16
    have stack17 : a17.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack16
    have mem17 : a17.mem = (((((s.mem).writeSize .q (stateAddr s 16) (BitVec.ofNat 64 q.newCount)).writeSize .q (stateAddr s q.last) (0)).writeSize .q (appendAddress s q) (q.request.size)).writeSize .q (stateAddr s (q.offset + 8)) (q.request.kind)).writeSize .q (outputAddr s) (BitVec.ofNat 64 q.offset) := mem16
    have result17 : a17.regs.rax = 0 := rfl
    have pc17 : a17.rip = base + 62#64  := by change a16.rip + 2#64 = _; rw [pc16, BitVec.add_assoc]; rfl
    have o16 := observeAt 16 (initial := s) (b := q) (s := a16) (t := a17)
      code16 frame16.live pc16 (fun h => nomatch h) (by change (a16.rip, ([] : List Access)) = (base + 60#64, []); rw [pc16]) (rfl)
    clear_value a16
    let final := (a17.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    have o17 := observeAt 17 (initial := s) (b := q) (s := a17) (t := final) code17 frame17.live pc17
      (fun _ => by rw [frame17.stack, stack17]; exact entry.returnCanonical)
      (by rw [observed17]; change (a17.rip, [(false, a17.regs.rsp, 8)]) = (base + 62#64, _); rw [pc17, frame17.stack] <;> simp [eventAt, offsets, stateAddr])
      (by change (a17.setReg .q .rsp (a17.regs.rsp + 8)).setRip (a17.mem.readSize .q a17.regs.rsp) = _; rw [frame17.stack, stack17])
    have serial : Retires base (callTrace base s q) s final := by
      unfold callTrace path; rw [if_pos fits]; exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.done _))))))))))))))))))
    refine ⟨final, serial, ?_, rfl, rfl, frame17.live, ?_, frame17.ambient, frame17.oracle, ?_⟩
    · simpa only [status, if_pos fits] using result17
    · simp only [referenceMemory, reference, if_pos fits, applyChange]; exact mem17
    · intro r keep
      exact (preserve a17 .q .rsp r _ (fun hit => keep (hit ▸ by decide))).trans (frame17.regs r keep)
  ·
    have target : a7.rip + 2#64 + 37#64 = base + 63#64 := by rw [pc7, BitVec.add_assoc, BitVec.add_assoc]; rfl
    let a18 := a7.setRip (base + 63#64)
    have frame18 : Tail s a18 := ⟨frame7.live, frame7.stack, frame7.ambient, frame7.oracle, frame7.regs⟩
    have pc18 : a18.rip = base + 63#64 := rfl
    have code18 : ImageLoaded base a18.mem := code7
    have mem18 : a18.mem = s.mem := mem7
    have stack18 : a18.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack7
    have o7 := observeAt 7 (initial := s) (b := q) (s := a7) (t := a18)
      code7 frame7.live pc7 (fun h => nomatch h) (by change (a7.rip, ([] : List Access)) = (base + 24#64, []); rw [pc7])
      (by simp only [effect, show (7 : Fin 20).val = 7 from rfl, branch7, show decide q.enough = false from decide_eq_false_iff_not.mpr fits, Bool.not_false, if_true]; change a7.setRipChecked (a7.rip + 2#64 + 37#64) = _; rw [target, ShellSize.X86_64.checked_branch _ _ entry.fullCanonical])
    clear_value a7
    let a19 := (a18.setReg .d .rax 1).setRip (a18.rip + 5)
    have frame19 : Tail s a19 := writeFrame frame18 .rax 1 .d 5 (by decide) (by decide)
    have code19 : ImageLoaded base a19.mem := code18
    have mem19 : a19.mem = s.mem := mem18
    have stack19 : a19.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := stack18
    have result19 : a19.regs.rax = 1 := rfl
    have pc19 : a19.rip = base + 68#64  := by change a18.rip + 5#64 = _; rw [pc18, BitVec.add_assoc]; rfl
    have o18 := observeAt 18 (initial := s) (b := q) (s := a18) (t := a19)
      code18 frame18.live pc18 (fun h => nomatch h) (by change (a18.rip, ([] : List Access)) = (base + 63#64, []); rw [pc18]) (rfl)
    clear_value a18
    let final := (a19.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    have o19 := observeAt 19 (initial := s) (b := q) (s := a19) (t := final) code19 frame19.live pc19
      (fun _ => by rw [frame19.stack, stack19]; exact entry.returnCanonical)
      (by rw [observed19]; change (a19.rip, [(false, a19.regs.rsp, 8)]) = (base + 68#64, _); rw [pc19, frame19.stack] <;> simp [eventAt, offsets, stateAddr])
      (by change (a19.setReg .q .rsp (a19.regs.rsp + 8)).setRip (a19.mem.readSize .q a19.regs.rsp) = _; rw [frame19.stack, stack19])
    have serial : Retires base (callTrace base s q) s final := by
      unfold callTrace path; rw [if_neg fits]; exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o18 (.next o19 (.done _))))))))))
    refine ⟨final, serial, ?_, rfl, rfl, frame19.live, ?_, frame19.ambient, frame19.oracle, ?_⟩
    · simpa only [status, if_neg fits] using result19
    · simp only [referenceMemory, reference, if_neg fits, applyChange]; exact mem19
    · intro r keep
      exact (preserve a19 .q .rsp r _ (fun hit => keep (hit ▸ by decide))).trans (frame19.regs r keep)

end Libp2p.QEvent.X86_64
