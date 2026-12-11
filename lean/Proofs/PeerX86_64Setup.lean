import Proofs.PeerX86_64Memory

namespace Libp2p.Peer.X86_64

open X86
open MplexHeader (Disjoint subspan)
open MplexHeader.X86_64 (spill call_effect)
open MplexHeader.X86_64.Memory (Agree)
open ConnHandle.X86_64 (subtract load_word set_descriptor)

variable [placement : Placement]

private theorem spills_preserve_fields {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (words : List StackWord) (offset : Nat)
    (fits : offset + 8 ≤ extent) :
    (words.foldl (spillSlot base s) s.mem).readSize .q
      (s.regs.rdi + BitVec.ofNat 64 offset) =
      s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 offset) := by
  have apart : Disjoint (s.regs.rdi + BitVec.ofNat 64 offset) 8 (privateStack s) 104 := by
    intro p a b
    exact e.stateFrame p (subspan (offset := offset) fits a) b
  have same := spills_agree base s s.mem words apart
  exact Mem.readN_congr _ _ _ 8 (fun i hi => same _ ⟨i, hi, rfl⟩)


private theorem again {base : Val} {s : Cpu}
    (outside : Disjoint base image.length (privateStack s) 104)
    (i : Nat) (fit : 8 + i + 8 ≤ 104) {m : Mem} (value : Val)
    (image : HasImage base m) : HasImage base (m.writeSize .q (frame s + BitVec.ofNat 64 i) value) := by
  apply image_agree (Agree.writeWord (fun _ _ => rfl) ?_) image
  rw [frame_offset]
  exact fun a code written => outside a code (subspan (offset := 8 + i) fit written)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem checked_setup {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (entry : Entry base s extent g) :
    let t := afterSetup s
    Retires base (setupTrace base s) s t ∧ t.rip = leaf base ∧ t.ms = none ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = descriptor s ∧ t.regs.rdx = s.regs.rsi ∧
      t.regs.rcx = slot s 7 ∧ t.regs.rsp = privateStack s ∧ t.mem = spent base s := by
  have run := entry.running
  have atBase := entry.entryPC
  have frame1 : frame s + 40#64 = descriptor s + 8#64 := by
    simp only [descriptor, BitVec.add_assoc]
    rfl
  have frame2 : frame s + 48#64 = descriptor s + 16#64 := by
    simp only [descriptor, BitVec.add_assoc]
    rfl
  have pushed : frame s - 8#64 = privateStack s := by
    rw [frame, privateStack, BitVec.sub_sub]
    rfl
  have code0 := entry.wrapper
  generalize S0 : step ⟨.bin .sub .q (.reg .rsp) (.imm 88#64), 4⟩ s = A
  have R0 := subtract_frame s run
  rw [S0] at R0
  have L0 : A.ms = none := R0.2.2.2
  have P0 : A.rip = base + 4#64 := by
    rw [R0.2.2.1, atBase]
  have SP0 : A.regs.rsp = frame s := congrArg Regs.rsp R0.1
  have Node0 : A.regs.rdi = s.regs.rdi := by rw [R0.1]
  have code1 : HasImage base A.mem := by
    rw [R0.2.1]
    exact code0
  generalize S1a : step ⟨.mov .q (.mem {base := some .rsp, disp := 56#64}) (.reg .rdi), 5⟩ A = A1
  have R1a := spill A L0 .rdi 56 5
  rw [show step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩ A = A1 from S1a] at R1a
  have L1a : A1.ms = none := R1a.2.2.2
  have P1a : A1.rip = base + 9#64 := by
    rw [R1a.2.2.1, P0, BitVec.add_assoc]
    rfl
  have SP1a : A1.regs.rsp = frame s := by rw [R1a.2.1]; exact SP0
  have Node1a : A1.regs.rdi = s.regs.rdi := by rw [R1a.2.1]; exact Node0
  have code1aspill : HasImage base A1.mem := by
    rw [R1a.1, SP0]
    exact again entry.wrapperFrame 56 (by decide) _ code1
  generalize S1 : step ⟨.mov .q (.mem {base := some .rsp, disp := 64#64}) (.reg .rdx), 5⟩ A1 = B
  have R1 := spill A1 L1a .rdx 64 5
  rw [show step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩ A1 = B from S1] at R1
  have L1 : B.ms = none := R1.2.2.2
  have P1 : B.rip = base + 14#64 := by
    rw [R1.2.2.1, P1a, BitVec.add_assoc]
    rfl
  have SP1 : B.regs.rsp = frame s := by rw [R1.2.1]; exact SP1a
  have Node1 : B.regs.rdi = s.regs.rdi := by rw [R1.2.1]; exact Node1a
  have code1spill : HasImage base B.mem := by
    rw [R1.1, SP1a]
    exact again entry.wrapperFrame 64 (by decide) _ code1aspill
  have code2 := code1spill
  have memorySpills : B.mem = ([5, 6] : List StackWord).foldl (spillSlot base s) s.mem := by
    rw [R1.1, R1a.1, R1a.2.1, R0.1, R0.2.1]
    change (s.mem.writeSize .q (frame s + 56#64) s.regs.rdi).writeSize .q
      (frame s + 64#64) s.regs.rdx = _
    rw [frame_offset s 56, frame_offset s 64]
    rfl
  generalize S2 : step ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩ B = C
  have R2 := move_arg B L1 .rdx .rsi
  rw [S2] at R2
  have L2 : C.ms = none := R2.2.2.2
  have P2 : C.rip = base + 17#64 := by
    rw [R2.2.2.1, P1, BitVec.add_assoc]
    rfl
  have SP2 : C.regs.rsp = frame s := by rw [R2.1]; exact SP1
  have Node2 : C.regs.rdi = s.regs.rdi := by rw [R2.1]; exact Node1
  have code3 : HasImage base C.mem := by
    rw [R2.2.1]
    exact code2
  generalize S3 : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1328#64}), 7⟩ C = D
  have R3 := load_word C L2 .rdi 1328 7
  have same3 : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1328}), 7⟩ C = D := S3
  rw [same3] at R3
  have L3 : D.ms = none := R3.2.2.2
  have P3 : D.rip = base + 24#64 := by
    rw [R3.2.2.1, P2, BitVec.add_assoc]
    rfl
  have SP3 : D.regs.rsp = frame s := by rw [R3.1]; exact SP2
  have Node3 : D.regs.rdi = s.regs.rdi := by rw [R3.1]; exact Node2
  have code4 : HasImage base D.mem := by
    rw [R3.2.1]
    exact code3
  generalize S4 : step ⟨.mov .q (.mem {base := some .rsp, disp := 32#64}) (.reg .rax), 5⟩ D = E
  have R4 := spill D L3 .rax 32 5
  have same4 : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ D = E := S4
  rw [same4] at R4
  have L4 : E.ms = none := R4.2.2.2
  have P4 : E.rip = base + 29#64 := by
    rw [R4.2.2.1, P3, BitVec.add_assoc]
    rfl
  have SP4 : E.regs.rsp = frame s := by rw [R4.2.1]; exact SP3
  have Node4 : E.regs.rdi = s.regs.rdi := by rw [R4.2.1]; exact Node3
  have code5 : HasImage base E.mem := by
    rw [R4.1, SP3]
    exact again entry.wrapperFrame 32 (by decide) _ code4
  generalize S5 : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1336#64}), 7⟩ E = F
  have R5 := load_word E L4 .rdi 1336 7
  have same5 : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1336}), 7⟩ E = F := S5
  rw [same5] at R5
  have L5 : F.ms = none := R5.2.2.2
  have P5 : F.rip = base + 36#64 := by
    rw [R5.2.2.1, P4, BitVec.add_assoc]
    rfl
  have SP5 : F.regs.rsp = frame s := by rw [R5.1]; exact SP4
  have Node5 : F.regs.rdi = s.regs.rdi := by rw [R5.1]; exact Node4
  have code6 : HasImage base F.mem := by
    rw [R5.2.1]
    exact code5
  generalize S6 : step ⟨.mov .q (.mem {base := some .rsp, disp := 40#64}) (.reg .rax), 5⟩ F = G
  have R6 := spill F L5 .rax 40 5
  have same6 : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩ F = G := S6
  rw [same6] at R6
  have L6 : G.ms = none := R6.2.2.2
  have P6 : G.rip = base + 41#64 := by
    rw [R6.2.2.1, P5, BitVec.add_assoc]
    rfl
  have SP6 : G.regs.rsp = frame s := by rw [R6.2.1]; exact SP5
  have Node6 : G.regs.rdi = s.regs.rdi := by rw [R6.2.1]; exact Node5
  have code7 : HasImage base G.mem := by
    rw [R6.1, SP5]
    exact again entry.wrapperFrame 40 (by decide) _ code6
  generalize S7 : step ⟨.mov .q (.mem {base := some .rsp, disp := 48#64}) (.imm 184#64), 9⟩ G = H
  have R7 := stride_word G L6
  rw [S7] at R7
  have L7 : H.ms = none := R7.2.2.2
  have P7 : H.rip = base + 50#64 := by
    rw [R7.2.2.1, P6, BitVec.add_assoc]
    rfl
  have SP7 : H.regs.rsp = frame s := by rw [R7.1]; exact SP6
  have Node7 : H.regs.rdi = s.regs.rdi := by rw [R7.1]; exact Node6
  have code8 : HasImage base H.mem := by
    rw [R7.2.1, SP6]
    exact again entry.wrapperFrame 48 (by decide) _ code7
  generalize S8 : step ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩ H = I
  have R8 := set_descriptor H L7
  rw [S8] at R8
  have L8 : I.ms = none := R8.2.2.2
  have P8 : I.rip = base + 55#64 := by
    rw [R8.2.2.1, P7, BitVec.add_assoc]
    rfl
  have SP8 : I.regs.rsp = frame s := by rw [R8.1]; exact SP7
  have Node8 : I.regs.rdi = s.regs.rdi := by rw [R8.1]; exact Node7
  have code9 : HasImage base I.mem := by
    rw [R8.2.1]
    exact code8
  generalize S8b : step ⟨.lea .q .rcx {base := some .rsp, disp := 72#64}, 5⟩ I = I1
  have R8b := set_temporary I L8
  rw [S8b] at R8b
  have L8b : I1.ms = none := R8b.2.2.2
  have P8b : I1.rip = base + 60#64 := by rw [R8b.2.2.1, P8, BitVec.add_assoc]; rfl
  have SP8b : I1.regs.rsp = frame s := by rw [R8b.1]; exact SP8
  have code9b : HasImage base I1.mem := by rw [R8b.2.1]; exact code9
  generalize S9 : step ⟨.call (.rel callDelta), 5⟩ I1 = J
  have returnPC : I1.rip + 5#64 = base + 65#64 := by rw [P8b, BitVec.add_assoc]; rfl
  have called : I1.rip + 5#64 + callDelta = leaf base := by rw [returnPC, call_target]
  have canCall : canonical (I1.rip + 5#64 + callDelta) = true := called ▸ entry.calleePC
  have R9 := call_effect I1 L8b callDelta canCall
  rw [S9] at R9
  have expected : afterSetup s = J := by
    change (step instructions[11]! (step instructions[10]! (step instructions[9]! (step instructions[8]! (step instructions[7]! (step instructions[6]! (step instructions[5]! (step instructions[4]! (step instructions[3]! (step instructions[2]! (step instructions[1]! (step instructions[0]! s)))))))))))) = J
    rw [show step instructions[0]! s = A from S0,
      show step instructions[1]! A = A1 from S1a,
      show step instructions[2]! A1 = B from S1,
      show step instructions[3]! B = C from S2,
      show step instructions[4]! C = D from S3,
      show step instructions[5]! D = E from S4,
      show step instructions[6]! E = F from S5,
      show step instructions[7]! F = G from S6,
      show step instructions[8]! G = H from S7,
      show step instructions[9]! H = I from S8,
      show step instructions[10]! I = I1 from S8b,
      show step instructions[11]! I1 = J from S9]
  dsimp only
  rw [expected]
  refine ⟨?_, R9.1.trans called, R9.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  all_goals try
    rw [R9.2.1, R8b.1, R8.1, R7.1, R6.2.1, R5.1, R4.2.1, R3.1, R2.1, R1.2.1, R1a.2.1, R0.1]
    first | rfl | exact frame_offset s 72 | simp [Regs.set, descriptor, frame, privateStack, BitVec.sub_sub]
  · rw [R9.2.2.1, returnPC, SP8b, pushed, R8b.2.1, R8.2.1, R7.2.1, SP6, frame2]
    have b : G.mem = F.mem.writeSize .q (frame s + 40#64) F.regs.rax := by
      change G.mem = F.mem.writeSize .q (frame s + 40) (F.regs.get .rax)
      rw [R6.1, SP5]
    have count : F.regs.rax = E.mem.readSize .q (s.regs.rdi + 1336#64) := by
      rw [R5.1]
      change E.mem.readSize .q (E.regs.rdi + 1336#64) = _
      rw [Node4]
    have start : D.regs.get .rax = s.mem.readSize .q (s.regs.rdi + 1328#64) := by
      rw [R3.1]
      change C.mem.readSize .q (C.regs.rdi + 1328#64) = _
      rw [Node2, R2.2.1, memorySpills]
      exact spills_preserve_fields entry [5,6] 1328 (by
        have := entry.valid.startAfterHeader
        have := entry.valid.inState
        omega)
    have m0 : E.mem = ([5,6,0] : List StackWord).foldl (spillSlot base s) s.mem := by
      rw [R4.1, start, SP3, R3.2.1, R2.2.1, memorySpills]
      change (([5,6] : List StackWord).foldl (spillSlot base s) s.mem).writeSize .q
        (frame s + 32#64) (s.mem.readSize .q (s.regs.rdi + 1328#64)) = _
      rw [show frame s + 32#64 = slot s 0 from (slot0 s).symm]
      rfl
    rw [b, frame1, count, R5.2.1, m0]
    have unchanged := spills_preserve_fields entry [5,6,0] 1336 (by
      have := entry.valid.startAfterHeader
      have := entry.valid.inState
      omega)
    rw [unchanged, ← slot1 s, ← slot2 s, ← slot3 s]
    rfl
  have step0 : Step base s A (base + 0#64, []) := by
    refine atSite 0 code0 run (by change s.rip = base + 0#64; rw [BitVec.add_zero, atBase]) S0 ?_
    change observation s ⟨.bin .sub .q (.reg .rsp) (.imm 88#64), 4⟩ = _
    change (s.rip, []) = _
    rw [atBase, BitVec.add_zero]
  have step1a : Step base A A1 (base + 4#64, [(true, slot s 5, 8)]) := by
    refine atSite 1 code1 L0 P0 S1a ?_
    change (A.rip, [(true, A.regs.rsp + 0#64 + 56#64, 8)]) = _
    rw [P0, SP0, BitVec.add_zero]
    exact congrArg (fun a => (base + 4#64, [(true, a, 8)])) (frame_offset s 56)
  have step1 : Step base A1 B (base + 9#64, [(true, slot s 6, 8)]) := by
    refine atSite 2 code1aspill L1a P1a S1 ?_
    change (A1.rip, [(true, A1.regs.rsp + 0#64 + 64#64, 8)]) = _
    rw [P1a, SP1a, BitVec.add_zero]
    exact congrArg (fun a => (base + 9#64, [(true, a, 8)])) (frame_offset s 64)
  have step2 : Step base B C (base + 14#64, []) := by
    refine atSite 3 code2 L1 P1 S2 ?_
    change observation B ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩ = _
    change (B.rip, []) = _
    rw [P1]
  have step3 : Step base C D (base + 17#64, [(false, s.regs.rdi + 1328#64, 8)]) := by
    refine atSite 4 code3 L2 P2 S3 ?_
    change observation C ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1328#64}), 7⟩ = _
    simp only [observation, Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        List.nil_append, List.append_nil, Bool.false_eq_true, if_false, BitVec.add_zero,
        P2, Node2, frame1, frame2]
    change (base + 17#64, [(false, s.regs.rdi + 0#64 + 1328#64, 8)]) = _
    rw [BitVec.add_zero]
  have step4 : Step base D E (base + 24#64, [(true, descriptor s, 8)]) := by
    refine atSite 5 code4 L3 P3 S4 ?_
    change observation D ⟨.mov .q (.mem {base := some .rsp, disp := 32#64}) (.reg .rax), 5⟩ = _
    simp only [observation, Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        List.nil_append, List.append_nil, Bool.false_eq_true, if_false, BitVec.add_zero,
        P3, SP3, frame1, frame2]
    change (base + 24#64, [(true, frame s + 0#64 + 32#64, 8)]) = _
    rw [BitVec.add_zero]
    rfl
  have step5 : Step base E F (base + 29#64, [(false, s.regs.rdi + 1336#64, 8)]) := by
    refine atSite 6 code5 L4 P4 S5 ?_
    change observation E ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1336#64}), 7⟩ = _
    simp only [observation, Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        List.nil_append, List.append_nil, Bool.false_eq_true, if_false, BitVec.add_zero,
        P4, Node4, frame1, frame2]
    change (base + 29#64, [(false, s.regs.rdi + 0#64 + 1336#64, 8)]) = _
    rw [BitVec.add_zero]
  have step6 : Step base F G (base + 36#64, [(true, descriptor s + 8#64, 8)]) := by
    refine atSite 7 code6 L5 P5 S6 ?_
    change observation F ⟨.mov .q (.mem {base := some .rsp, disp := 40#64}) (.reg .rax), 5⟩ = _
    simp only [observation, Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        List.nil_append, List.append_nil, Bool.false_eq_true, if_false, BitVec.add_zero,
        P5, SP5, frame1, frame2]
    change (base + 36#64, [(true, frame s + 0#64 + 40#64, 8)]) = _
    rw [BitVec.add_zero, frame1]
  have step7 : Step base G H (base + 41#64, [(true, descriptor s + 16#64, 8)]) := by
    refine atSite 8 code7 L6 P6 S7 ?_
    change observation G ⟨.mov .q (.mem {base := some .rsp, disp := 48#64}) (.imm 184#64), 9⟩ = _
    simp only [observation, Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        List.nil_append, List.append_nil, Bool.false_eq_true, if_false, BitVec.add_zero,
        P6, SP6, frame1, frame2]
    change (base + 41#64, [(true, frame s + 0#64 + 48#64, 8)]) = _
    rw [BitVec.add_zero, frame2]
  have step8 : Step base H I (base + 50#64, []) := by
    refine atSite 9 code8 L7 P7 S8 ?_
    change observation H ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩ = _
    change (H.rip, []) = _
    rw [P7]
  have step8b : Step base I I1 (base + 55#64, []) := by
    refine atSite 10 code9 L8 P8 S8b ?_
    change (I.rip, []) = _
    rw [P8]
  have step9 : Step base I1 J (base + 60#64, [(true, privateStack s, 8)]) := by
    refine atSite 11 code9b L8b P8b S9 ?_
    change (I1.rip, [(true, I1.regs.rsp - 8#64, 8)]) = _
    rw [P8b, SP8b, pushed]
  change Retires base (_ :: (base + 4#64, [(true, frame s + 56#64, 8)]) ::
    (base + 9#64, [(true, frame s + 64#64, 8)]) :: _) s J
  rw [show frame s + 56#64 = slot s 5 from frame_offset s 56,
    show frame s + 64#64 = slot s 6 from frame_offset s 64]
  exact (.next step0 (.next step1a (.next step1 (.next step2 (.next step3 (.next step4 (.next step5 (.next step6 (.next step7 (.next step8 (.next step8b (.next step9 (.done J)))))))))))))

end Libp2p.Peer.X86_64
