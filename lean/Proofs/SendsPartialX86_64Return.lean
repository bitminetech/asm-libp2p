import Proofs.SendsPartialX86_64Topic
import Proofs.SendsPartialX86_64SuffixSteps

namespace Libp2p.SendsPartial.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64 (reload add_effect)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

private theorem saved_agree (base : Addr) (s : Cpu) {p : Addr} {n : Nat}
    (apart : Disjoint p n (frame s) 56) : Agree (savedMemory base s) s.mem p n :=
  (topic_agree base s apart).writeWord (fun a r slot =>
    apart a r (slot_frame s 5 (by decide) slot))

private theorem saved_word (base : Addr) (s : Cpu) (i : Fin 7) (notTopic : i ≠ 5) (notLink : i ≠ 0) :
    (savedMemory base s).readSize .q (slot s i.val) = (flagsMemory base s).readSize .q (slot s i.val) := by
  have shape : savedMemory base s =
      ((flagsMemory base s).writeSize .q (slot s 0) (topicResume base)).writeSize
        .q (slot s 5) (topicOffset s) := rfl
  rw [shape,
    readWord_disjoint _ (slot s i.val) (slot s 5) _ (slot_disjoint i 5 notTopic),
    readWord_disjoint _ (slot s i.val) (slot s 0) _ (slot_disjoint i 0 notLink)]

private theorem savedStateWord (base : Addr) (s : Cpu) :
    (savedMemory base s).readSize .q (slot s 1) = stateAddr s :=
  (saved_word base s 1 (by decide) (by decide)).trans (flagsStateWord base s)

private theorem savedFlagsWord (base : Addr) (s : Cpu) :
    (savedMemory base s).readSize .q (slot s 4) = (flagsInput s).result :=
  (saved_word base s 4 (by decide) (by decide)).trans
    (readSize_writeSize_q (prefixMemory base s) (slot s 4) (flagsInput s).result)

private theorem savedTopicWord (base : Addr) (s : Cpu) :
    (savedMemory base s).readSize .q (slot s 5) = topicOffset s :=
  readSize_writeSize_q (topicMemory base s) (slot s 5) (topicOffset s)

private theorem savedOutputWord (base : Addr) (s : Cpu) :
    (savedMemory base s).readSize .q (slot s 3) = outputAddr s := by
  have saved : (savedMemory base s).readSize .q (slot s 3) = _ := saved_word base s 3 (by decide) (by decide)
  rw [saved]
  change (flagsMemory base s).readSize .q (slot s 3) = _
  unfold flagsMemory prefixMemory
  dsimp only
  rw [readWord_disjoint _ (slot s 3) (slot s 4) _ (slot_disjoint (s := s) (i := 3) (j := 4) (by decide)),
    readWord_disjoint _ (slot s 3) (slot s 0) _ (slot_disjoint (s := s) (i := 3) (j := 0) (by decide))]
  exact readSize_writeSize_q _ _ _

private theorem final_return_word {rights : Rights} {base : Addr} {s : Cpu}
    (e : Entry rights base s) :
    (finalMemory base s).readSize .q s.regs.rsp = callerReturn s := by
  have address : slot s 6 = s.regs.rsp := by
    unfold slot frame
    exact BitVec.sub_add_cancel _ 48#64
  rw [← address]
  have apart : Disjoint (slot s 6) 8 (outputAddr s) 8 :=
    fun a stack out => e.outputFrame a out (slot_frame s 6 (by decide) stack)
  unfold finalMemory
  have saved : (savedMemory base s).readSize .q (slot s 6) = _ := saved_word base s 6 (by decide) (by decide)
  rw [readWord_disjoint _ (slot s 6) (outputAddr s) _ apart, saved]
  change (flagsMemory base s).readSize .q (slot s 6) = _
  unfold flagsMemory prefixMemory
  dsimp only
  rw [readWord_disjoint _ (slot s 6) (slot s 4) _ (slot_disjoint (s := s) (i := 6) (j := 4) (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 0) _ (slot_disjoint (s := s) (i := 6) (j := 0) (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 3) _ (slot_disjoint (s := s) (i := 6) (j := 3) (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 2) _ (slot_disjoint (s := s) (i := 6) (j := 2) (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 1) _ (slot_disjoint (s := s) (i := 6) (j := 1) (by decide))]
  rw [address]
  rfl

private theorem address_from_offset (s : Cpu) :
    topicOffset s + stateAddr s + 8#64 = topicAddress s := by
  unfold topicOffset topicAddress PartialFlags.offset topicFlagsOffset
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 _), BitVec.add_assoc]

private theorem topic_flags {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) :
    (savedMemory base s).readSize .q (topicAddress s) = (input s).topicFlags :=
  read_subspan (saved_agree base s e.stateFrame) (flagsWithinTopic e.layout)

private theorem result_word (s : Cpu) :
    (((input s).topicFlags >>> (2 : Nat)) &&& ((flagsInput s).result >>> (1 : Nat))) &&& 1#64 =
      (input s).outcome := by
  have result := resultFromCallees (input s).enabled (input s).capability
    (input s).subscription (input s).topicFlags
  rw [BitVec.and_comm ((input s).topicFlags >>> (2 : Nat)) _]
  exact result

private theorem suffix_grants {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s)
    (i : Fin 24) (suffix : 11 ≤ i.val) : grant rights (wrapperAccess base s i.val) := by
  obtain ⟨i, within⟩ := i
  simp only at suffix
  have which : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
      i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro w a n member <;> simp only [wrapperAccess, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at member <;>
    rcases member with ⟨rfl,rfl,rfl⟩
  · exact e.stackReadable 5
  · exact e.stackReadable 1
  · exact e.stateReadable _ _ (flagsWithinTopic e.layout)
  · exact e.stackReadable 4
  · exact e.stackReadable 3
  · exact e.outputWritable
  · exact e.stackReadable 6


theorem suffix_run {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (pc : t.rip = topicResume base) (live : t.ms = none)
    (sp : t.regs.rsp = localStack s) (mem : t.mem = savedMemory base s) :
    ∃ u, Retires rights base ((List.range 13).map (fun i => wrapperAccess base s (i + 11))) t u ∧
      u.rip = callerReturn s ∧ u.ms = none ∧ u.regs.rsp = s.regs.rsp + 8 ∧
      u.mem = finalMemory base s ∧ u.regs.rax = status := by
  have code (a : Addr) (inside : Span base image.length a) : rights.execute a 1 :=
    e.executable a (.inl inside)
  have pc11 : t.rip = site base 11 := pc
  have live11 := live
  have sp11 := sp
  have mem11 := mem
  have image11 : HasImage base t.mem := by
    rw [mem]
    exact image_agree (saved_agree base s (fun a i f => e.frameImage a f i)) e.wrapperImage
  generalize r11 : step instructions[11]! t = a12
  have h11 : a12.regs = t.regs.set .rax (topicOffset s) ∧ a12.mem = t.mem ∧
      a12.rip = t.rip + 5#64 ∧ a12.ms = none := by
    rw [← r11]
    have h := reload t live11 .rax 32 5
    have loc : localStack s + 32 = slot s 5 := local_slot s 4
    dsimp only at h
    rw [sp11, mem11, loc, savedTopicWord] at h
    rw [mem11]
    exact h
  have live12 := h11.2.2.2
  have mem12 := h11.2.1.trans mem11
  have pc12 : a12.rip = site base 12 := by
    rw [h11.2.2.1, pc11, site, BitVec.add_assoc]
    rfl
  have sp12 : a12.regs.rsp = localStack s := by rw [h11.1]; exact sp11
  have image12 : HasImage base a12.mem := h11.2.1.symm ▸ image11
  have rax12 : a12.regs.rax = topicOffset s := by rw [h11.1]; rfl
  generalize r12 : step instructions[12]! a12 = a13
  have h12 : a13.regs = a12.regs.set .rax (topicOffset s + stateAddr s) ∧ a13.mem = a12.mem ∧
      a13.rip = a12.rip + 4#64 ∧ a13.ms = none := by
    rw [← r12]
    have h := add_state a12 live12
    have loc : localStack s = slot s 1 := by simpa using local_slot s 0
    dsimp only at h
    rw [rax12, sp12, loc, mem12, savedStateWord] at h
    rw [mem12]
    exact h
  have live13 := h12.2.2.2
  have mem13 := h12.2.1.trans mem12
  have pc13 : a13.rip = site base 13 := by
    rw [h12.2.2.1, pc12, site, BitVec.add_assoc]
    rfl
  have sp13 : a13.regs.rsp = localStack s := by rw [h12.1]; exact sp12
  have image13 : HasImage base a13.mem := h12.2.1.symm ▸ image12
  have rax13 : a13.regs.rax = topicOffset s + stateAddr s := by rw [h12.1]; rfl
  generalize r13 : step instructions[13]! a13 = a14
  have h13 : a14.regs = a13.regs.set .rax ((input s).topicFlags) ∧ a14.mem = a13.mem ∧
      a14.rip = a13.rip + 4#64 ∧ a14.ms = none := by
    rw [← r13]
    have h := QClose.X86_64.load_word a13 live13 .rax .rax 8 4
    dsimp only at h
    have loc : a13.regs.get .rax + 8 = topicAddress s := by
      change a13.regs.rax + 8#64 = _
      rw [rax13, address_from_offset]
    rw [loc, mem13, topic_flags e] at h
    rw [mem13]
    exact h
  have live14 := h13.2.2.2
  have mem14 := h13.2.1.trans mem13
  have pc14 : a14.rip = site base 14 := by
    rw [h13.2.2.1, pc13, site, BitVec.add_assoc]
    rfl
  have sp14 : a14.regs.rsp = localStack s := by rw [h13.1]; exact sp13
  have image14 : HasImage base a14.mem := h13.2.1.symm ▸ image13
  have rax14 : a14.regs.rax = (input s).topicFlags := by rw [h13.1]; rfl
  generalize r14 : step instructions[14]! a14 = a15
  have h14 : a15.regs = a14.regs.set .rax ((input s).topicFlags >>> (2 : Nat)) ∧ a15.mem = a14.mem ∧
      a15.rip = a14.rip + 4#64 ∧ a15.ms = none := by
    rw [← r14]
    have h := shift_right a14 live14 .rax 2 4 (by decide) (by decide)
    change _ = a14.regs.set .rax (a14.regs.rax >>> (2 : Nat)) ∧ _ at h
    rw [rax14] at h
    exact h
  have live15 := h14.2.2.2
  have mem15 := h14.2.1.trans mem14
  have pc15 : a15.rip = site base 15 := by
    rw [h14.2.2.1, pc14, site, BitVec.add_assoc]
    rfl
  have sp15 : a15.regs.rsp = localStack s := by rw [h14.1]; exact sp14
  have image15 : HasImage base a15.mem := h14.2.1.symm ▸ image14
  have rax15 : a15.regs.rax = (input s).topicFlags >>> (2 : Nat) := by rw [h14.1]; rfl
  generalize r15 : step instructions[15]! a15 = a16
  have h15 : a16.regs = a15.regs.set .rcx ((flagsInput s).result) ∧ a16.mem = a15.mem ∧
      a16.rip = a15.rip + 5#64 ∧ a16.ms = none := by
    rw [← r15]
    have h := reload a15 live15 .rcx 24 5
    have loc : localStack s + 24 = slot s 4 := local_slot s 3
    dsimp only at h
    rw [sp15, mem15, loc, savedFlagsWord] at h
    rw [mem15]
    exact h
  have live16 := h15.2.2.2
  have mem16 := h15.2.1.trans mem15
  have pc16 : a16.rip = site base 16 := by
    rw [h15.2.2.1, pc15, site, BitVec.add_assoc]
    rfl
  have sp16 : a16.regs.rsp = localStack s := by rw [h15.1]; exact sp15
  have image16 : HasImage base a16.mem := h15.2.1.symm ▸ image15
  have rax16 := (show a16.regs.rax = a15.regs.rax by rw [h15.1]; rfl).trans rax15
  have rcx16 : a16.regs.rcx = (flagsInput s).result := by rw [h15.1]; rfl
  generalize r16 : step instructions[16]! a16 = a17
  have h16 : a17.regs = a16.regs.set .rcx ((flagsInput s).result >>> (1 : Nat)) ∧ a17.mem = a16.mem ∧
      a17.rip = a16.rip + 3#64 ∧ a17.ms = none := by
    rw [← r16]
    have h := shift_right a16 live16 .rcx 1 3 (by decide) (by decide)
    change _ = a16.regs.set .rcx (a16.regs.rcx >>> (1 : Nat)) ∧ _ at h
    rw [rcx16] at h
    exact h
  have live17 := h16.2.2.2
  have mem17 := h16.2.1.trans mem16
  have pc17 : a17.rip = site base 17 := by
    rw [h16.2.2.1, pc16, site, BitVec.add_assoc]
    rfl
  have sp17 : a17.regs.rsp = localStack s := by rw [h16.1]; exact sp16
  have image17 : HasImage base a17.mem := h16.2.1.symm ▸ image16
  have rax17 := (show a17.regs.rax = a16.regs.rax by rw [h16.1]; rfl).trans rax16
  have rcx17 : a17.regs.rcx = (flagsInput s).result >>> (1 : Nat) := by rw [h16.1]; rfl
  generalize r17 : step instructions[17]! a17 = a18
  have h17 : a18.regs = a17.regs.set .rax (((input s).topicFlags >>> (2 : Nat)) &&& ((flagsInput s).result >>> (1 : Nat))) ∧ a18.mem = a17.mem ∧
      a18.rip = a17.rip + 3#64 ∧ a18.ms = none := by
    rw [← r17]
    have h := and_flags a17 live17
    dsimp only at h
    rw [rax17, rcx17] at h
    exact h
  have live18 := h17.2.2.2
  have mem18 := h17.2.1.trans mem17
  have pc18 : a18.rip = site base 18 := by
    rw [h17.2.2.1, pc17, site, BitVec.add_assoc]
    rfl
  have sp18 : a18.regs.rsp = localStack s := by rw [h17.1]; exact sp17
  have image18 : HasImage base a18.mem := h17.2.1.symm ▸ image17
  have rax18 : a18.regs.rax = ((input s).topicFlags >>> (2 : Nat)) &&& ((flagsInput s).result >>> (1 : Nat)) := by rw [h17.1]; rfl
  have rcx18 := (show a18.regs.rcx = a17.regs.rcx by rw [h17.1]; rfl).trans rcx17
  generalize r18 : step instructions[18]! a18 = a19
  have h18 : a19.regs = a18.regs.set .rax ((input s).outcome) ∧ a19.mem = a18.mem ∧
      a19.rip = a18.rip + 3#64 ∧ a19.ms = none := by
    rw [← r18]
    have h := keep_bit a18 live18
    dsimp only at h
    rw [rax18, result_word] at h
    exact h
  have live19 := h18.2.2.2
  have mem19 := h18.2.1.trans mem18
  have pc19 : a19.rip = site base 19 := by
    rw [h18.2.2.1, pc18, site, BitVec.add_assoc]
    rfl
  have sp19 : a19.regs.rsp = localStack s := by rw [h18.1]; exact sp18
  have image19 : HasImage base a19.mem := h18.2.1.symm ▸ image18
  have rax19 : a19.regs.rax = (input s).outcome := by rw [h18.1]; rfl
  have rcx19 := (show a19.regs.rcx = a18.regs.rcx by rw [h18.1]; rfl).trans rcx18
  generalize r19 : step instructions[19]! a19 = a20
  have h19 : a20.regs = a19.regs.set .rdx (outputAddr s) ∧ a20.mem = a19.mem ∧
      a20.rip = a19.rip + 5#64 ∧ a20.ms = none := by
    rw [← r19]
    have h := reload a19 live19 .rdx 16 5
    have loc : localStack s + 16 = slot s 3 := local_slot s 2
    dsimp only at h
    rw [sp19, mem19, loc, savedOutputWord] at h
    rw [mem19]
    exact h
  have live20 := h19.2.2.2
  have mem20 := h19.2.1.trans mem19
  have pc20 : a20.rip = site base 20 := by
    rw [h19.2.2.1, pc19, site, BitVec.add_assoc]
    rfl
  have sp20 : a20.regs.rsp = localStack s := by rw [h19.1]; exact sp19
  have image20 : HasImage base a20.mem := h19.2.1.symm ▸ image19
  have rax20 := (show a20.regs.rax = a19.regs.rax by rw [h19.1]; rfl).trans rax19
  have rcx20 := (show a20.regs.rcx = a19.regs.rcx by rw [h19.1]; rfl).trans rcx19
  have rdx20 : a20.regs.rdx = outputAddr s := by rw [h19.1]; rfl
  generalize r20 : step instructions[20]! a20 = a21
  have h20 : a21.mem = finalMemory base s ∧ a21.regs = a20.regs ∧
      a21.rip = a20.rip + 3#64 ∧ a21.ms = none := by
    rw [← r20]
    have h := store_result a20 live20
    dsimp only at h
    rw [mem20, rdx20, rax20] at h
    exact h
  have live21 := h20.2.2.2
  have pc21 : a21.rip = site base 21 := by rw [h20.2.2.1, pc20, site, BitVec.add_assoc]; rfl
  have image21 : HasImage base a21.mem := by
    rw [h20.1]
    exact image_agree ((saved_agree base s (fun a i f => e.frameImage a f i)).writeWord
      (fun a i out => e.outputImage a out i)) e.wrapperImage
  generalize r21 : step instructions[21]! a21 = a22
  have h21 := zero_status a21 live21
  dsimp only at h21
  rw [r21] at h21
  have live22 := h21.2.2.2
  have pc22 : a22.rip = site base 22 := by rw [h21.2.2.1, pc21, site, BitVec.add_assoc]; rfl
  have image22 : HasImage base a22.mem := h21.2.1.symm ▸ image21
  generalize r22 : step instructions[22]! a22 = a23
  have h22 : a23.regs = {a22.regs with rsp := a22.regs.rsp + 40#64} ∧
      a23.mem = a22.mem ∧ a23.rip = a22.rip + 4#64 ∧ a23.ms = none := by
    rw [← r22]
    exact add_effect a22 live22 .rsp 40
  have live23 := h22.2.2.2
  have pc23 : a23.rip = site base 23 := by rw [h22.2.2.1, pc22, site, BitVec.add_assoc]; rfl
  have image23 : HasImage base a23.mem := h22.2.1.symm ▸ image22
  have sp23 : a23.regs.rsp = s.regs.rsp := by
    rw [h22.1]
    change a22.regs.rsp + 40#64 = _
    rw [h21.1, h20.2.1]
    change a20.regs.rsp + 40#64 = _
    rw [sp20]
    exact BitVec.sub_add_cancel _ _
  have returnAddress : a23.mem.readSize .q a23.regs.rsp = callerReturn s := by
    rw [sp23, h22.2.1, h21.2.1, h20.1]
    exact final_return_word e
  generalize r23 : step instructions[23]! a23 = u
  have h23 := VarintPut.X86_64.return_effect a23 live23 (returnAddress.symm ▸ e.returnCanonical)
  have actual : step (⟨.ret, 1⟩ : Instr) a23 = u := r23
  dsimp only at h23
  rw [actual] at h23
  have step11 : Step rights base t a12 (wrapperAccess base s 11) := by
    apply atSite 11 code image11 live11 pc11 r11 _ (suffix_grants e 11 (by decide))
    change (t.rip, [(false,t.regs.rsp + 0#64 + 32#64,8)]) = (site base 11, [(false,slot s 5,8)])
    have loc : localStack s + 32#64 = slot s 5 := local_slot s 4
    simp only [pc11, BitVec.add_zero, sp11, loc]
  have step12 : Step rights base a12 a13 (wrapperAccess base s 12) := by
    apply atSite 12 code image12 live12 pc12 r12 _ (suffix_grants e 12 (by decide))
    change (a12.rip, [(false,a12.regs.rsp + 0#64 + 0#64,8)]) = (site base 12, [(false,slot s 1,8)])
    have loc : localStack s + 0#64 = slot s 1 := local_slot s 0
    simp only [pc12, BitVec.add_zero, sp12, loc]
  have step13 : Step rights base a13 a14 (wrapperAccess base s 13) := by
    apply atSite 13 code image13 live13 pc13 r13 _ (suffix_grants e 13 (by decide))
    change (a13.rip, [(false,a13.regs.rax + 0#64 + 8#64,8)]) = (site base 13, [(false,topicAddress s,8)])
    simp only [pc13, BitVec.add_zero, rax13, address_from_offset]
  have step14 : Step rights base a14 a15 (wrapperAccess base s 14) := by
    apply atSite 14 code image14 live14 pc14 r14 _ (suffix_grants e 14 (by decide))
    change (a14.rip, ([] : List Access)) = _
    rw [pc14]; rfl
  have step15 : Step rights base a15 a16 (wrapperAccess base s 15) := by
    apply atSite 15 code image15 live15 pc15 r15 _ (suffix_grants e 15 (by decide))
    change (a15.rip, [(false,a15.regs.rsp + 0#64 + 24#64,8)]) = (site base 15, [(false,slot s 4,8)])
    have loc : localStack s + 24#64 = slot s 4 := local_slot s 3
    simp only [pc15, BitVec.add_zero, sp15, loc]
  have step16 : Step rights base a16 a17 (wrapperAccess base s 16) := by
    apply atSite 16 code image16 live16 pc16 r16 _ (suffix_grants e 16 (by decide))
    change (a16.rip, ([] : List Access)) = _
    rw [pc16]; rfl
  have step17 : Step rights base a17 a18 (wrapperAccess base s 17) := by
    apply atSite 17 code image17 live17 pc17 r17 _ (suffix_grants e 17 (by decide))
    change (a17.rip, ([] : List Access)) = _
    rw [pc17]; rfl
  have step18 : Step rights base a18 a19 (wrapperAccess base s 18) := by
    apply atSite 18 code image18 live18 pc18 r18 _ (suffix_grants e 18 (by decide))
    change (a18.rip, ([] : List Access)) = _
    rw [pc18]; rfl
  have step19 : Step rights base a19 a20 (wrapperAccess base s 19) := by
    apply atSite 19 code image19 live19 pc19 r19 _ (suffix_grants e 19 (by decide))
    change (a19.rip, [(false,a19.regs.rsp + 0#64 + 16#64,8)]) = (site base 19, [(false,slot s 3,8)])
    have loc : localStack s + 16#64 = slot s 3 := local_slot s 2
    simp only [pc19, BitVec.add_zero, sp19, loc]
  have step20 : Step rights base a20 a21 (wrapperAccess base s 20) := by
    apply atSite 20 code image20 live20 pc20 r20 _ (suffix_grants e 20 (by decide))
    change (a20.rip, [(true,a20.regs.rdx + 0#64 + 0#64,8)]) = (site base 20, [(true,outputAddr s,8)])
    simp only [pc20, BitVec.add_zero, rdx20]
  have step21 : Step rights base a21 a22 (wrapperAccess base s 21) := by
    apply atSite 21 code image21 live21 pc21 r21 _ (suffix_grants e 21 (by decide))
    change (a21.rip, ([] : List Access)) = _
    rw [pc21]; rfl
  have step22 : Step rights base a22 a23 (wrapperAccess base s 22) := by
    apply atSite 22 code image22 live22 pc22 r22 _ (suffix_grants e 22 (by decide))
    change (a22.rip, ([] : List Access)) = _
    rw [pc22]; rfl
  have step23 : Step rights base a23 u (wrapperAccess base s 23) := by
    apply atSite 23 code image23 live23 pc23 r23 _ (suffix_grants e 23 (by decide))
    change (a23.rip, [(false,a23.regs.rsp,8)]) = (site base 23, [(false,slot s 6,8)])
    have loc : s.regs.rsp = slot s 6 := (BitVec.sub_add_cancel _ 48#64).symm
    simp only [pc23, sp23, loc]
  refine ⟨u, (.next step11 (.next step12 (.next step13 (.next step14 (.next step15 (.next step16 (.next step17 (.next step18 (.next step19 (.next step20 (.next step21 (.next step22 (.next step23 (.done u)))))))))))))), h23.1.trans returnAddress, h23.2.2.2, ?_, ?_, ?_⟩
  · rw [h23.2.2.1, sp23]
  · exact h23.2.1.trans (h22.2.1.trans (h21.2.1.trans h20.1))
  · rw [h23.2.2.1, h22.1, h21.1]; rfl

end Libp2p.SendsPartial.X86_64
