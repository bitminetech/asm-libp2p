import Proofs.SendsPartialX86_64Flags

namespace Libp2p.SendsPartial.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64 (reload add_effect call_effect)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

structure FlagsReturned (base : Addr) (s t : Cpu) : Prop where
  pc : t.rip = flagsResume base
  running : t.ms = none
  sp : t.regs.rsp = localStack s
  memory : t.mem = flagsMemory base s

def topicMemory (base : Addr) (s : Cpu) : Mem :=
  (flagsMemory base s).writeSize .q (slot s 0) (topicResume base)

structure TopicReady (base : Addr) (s t : Cpu) : Prop where
  pc : t.rip = topicEntry base
  running : t.ms = none
  sp : t.regs.rsp = slot s 0
  state : t.regs.rdi = stateAddr s
  query : t.regs.rsi = topicIndexAddr s
  output : t.regs.rdx = slot s 5
  memory : t.mem = topicMemory base s

theorem flags_agree (base : Addr) (s : Cpu) {p : Addr} {n : Nat}
    (apart : Disjoint p n (frame s) 56) : Agree (flagsMemory base s) s.mem p n :=
  (prefix_agree base s apart).writeWord (fun a r slot =>
    apart a r (slot_frame s 4 (by decide) slot))

theorem topic_agree (base : Addr) (s : Cpu) {p : Addr} {n : Nat}
    (apart : Disjoint p n (frame s) 56) : Agree (topicMemory base s) s.mem p n :=
  (flags_agree base s apart).writeWord (fun a r slot =>
    apart a r (slot_frame s 0 (by decide) slot))

theorem flagsStateWord (base : Addr) (s : Cpu) :
    (flagsMemory base s).readSize .q (slot s 1) = stateAddr s := by
  unfold flagsMemory prefixMemory
  dsimp only
  rw [readWord_disjoint _ (slot s 1) (slot s 4) _ (slot_disjoint (i := 1) (j := 4) (by decide)),
    readWord_disjoint _ (slot s 1) (slot s 0) _ (slot_disjoint (i := 1) (j := 0) (by decide)),
    readWord_disjoint _ (slot s 1) (slot s 3) _ (slot_disjoint (i := 1) (j := 3) (by decide)),
    readWord_disjoint _ (slot s 1) (slot s 2) _ (slot_disjoint (i := 1) (j := 2) (by decide))]
  exact readSize_writeSize_q _ _ _

theorem flagsQueryWord (base : Addr) (s : Cpu) :
    (flagsMemory base s).readSize .q (slot s 2) = queryAddr s := by
  unfold flagsMemory prefixMemory
  dsimp only
  rw [readWord_disjoint _ (slot s 2) (slot s 4) _ (slot_disjoint (i := 2) (j := 4) (by decide)),
    readWord_disjoint _ (slot s 2) (slot s 0) _ (slot_disjoint (i := 2) (j := 0) (by decide)),
    readWord_disjoint _ (slot s 2) (slot s 3) _ (slot_disjoint (i := 2) (j := 3) (by decide))]
  exact readSize_writeSize_q _ _ _

private theorem lea_topic (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s
    t.regs = s.regs.set .rdx (s.regs.rsp + 32#64) ∧ t.mem = s.mem ∧
    t.rip = s.rip + 5#64 ∧ t.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

theorem bridge_run {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (f : FlagsReturned base s t) :
    ∃ u, Retires rights base ([6,7,8,9,10].map (wrapperAccess base s)) t u ∧
      TopicReady base s u := by
  generalize r6 : step instructions[6]! t = a
  have h6 : a.regs = t.regs.set .rdi (stateAddr s) ∧ a.mem = t.mem ∧ a.rip = t.rip + 4#64 ∧ a.ms = none := by
    rw [← r6]
    have h := reload t f.running .rdi 0 4
    have loc : localStack s + 0 = slot s 1 := local_slot s 0
    dsimp only at h
    rw [f.sp, f.memory, loc, flagsStateWord] at h
    rw [f.memory]
    exact h
  have aSP : a.regs.rsp = localStack s := by rw [h6.1]; exact f.sp
  generalize r7 : step instructions[7]! a = b
  have h7 : b.regs = a.regs.set .rsi (queryAddr s) ∧ b.mem = a.mem ∧ b.rip = a.rip + 5#64 ∧ b.ms = none := by
    rw [← r7]
    have h := reload a h6.2.2.2 .rsi 8 5
    have loc : localStack s + 8 = slot s 2 := local_slot s 1
    dsimp only at h
    rw [aSP, h6.2.1, f.memory, loc, flagsQueryWord] at h
    rw [h6.2.1, f.memory]
    exact h
  generalize r8 : step instructions[8]! b = c
  have h8 : c.regs = b.regs.set .rsi (topicIndexAddr s) ∧ c.mem = b.mem ∧
      c.rip = b.rip + 4#64 ∧ c.ms = none := by
    rw [← r8]
    have h := add_effect b h7.2.2.2 .rsi 8
    simpa [h7.1, Regs.get, Regs.set, topicIndexAddr] using h
  have cSP : c.regs.rsp = localStack s := by
    rw [h8.1, h7.1]
    exact aSP
  generalize r9 : step instructions[9]! c = d
  have h9 : d.regs = c.regs.set .rdx (slot s 5) ∧ d.mem = c.mem ∧ d.rip = c.rip + 5#64 ∧ d.ms = none := by
    rw [← r9]
    have h := lea_topic c h8.2.2.2
    simpa [cSP, ← local_slot s 4] using h
  have readyPC : d.rip + 5#64 = topicResume base := by
    rw [h9.2.2.1, h8.2.2.1, h7.2.2.1, h6.2.2.1, f.pc]
    simp [topicResume, flagsResume, BitVec.add_assoc]
  have readySP : d.regs.rsp - 8#64 = slot s 0 := by
    rw [h9.1]
    change c.regs.rsp - 8#64 = _
    rw [cSP, nested_slot]
  have target : canonical (d.rip + 5#64 + (-23043#64)) = true := by
    rw [readyPC, topic_target]
    exact e.topicCanonical
  generalize r10 : step instructions[10]! d = u
  have h10 : u.rip = topicEntry base ∧ u.regs = {d.regs with rsp := slot s 0} ∧
      u.mem = d.mem.writeSize .q (slot s 0) (topicResume base) ∧ u.ms = none := by
    rw [← r10]
    simpa only [readyPC, readySP, topic_target] using call_effect d h9.2.2.2 (-23043#64) target
  have code (p : Addr) (inside : Span base image.length p) : rights.execute p 1 :=
    e.executable p (.inl inside)
  have image : HasImage base t.mem := by
    rw [f.memory]
    exact image_agree (flags_agree base s (fun a pc stack => e.frameImage a stack pc)) e.wrapperImage
  have ai : HasImage base a.mem := h6.2.1 ▸ image
  have bi : HasImage base b.mem := h7.2.1 ▸ ai
  have ci : HasImage base c.mem := h8.2.1 ▸ bi
  have di : HasImage base d.mem := h9.2.1 ▸ ci
  have p6 : t.rip = site base 6 := f.pc
  have p7 : a.rip = site base 7 := by rw [h6.2.2.1, f.pc]; simp [flagsResume, site, offsets, BitVec.add_assoc]
  have p8 : b.rip = site base 8 := by rw [h7.2.2.1, p7]; simp [site, offsets, BitVec.add_assoc]
  have p9 : c.rip = site base 9 := by rw [h8.2.2.1, p8]; simp [site, offsets, BitVec.add_assoc]
  have p10 : d.rip = site base 10 := by rw [h9.2.2.1, p9]; simp [site, offsets, BitVec.add_assoc]
  have onlyRead (i : Fin 7) (pc : Addr) : grant rights (pc, [(false, slot s i.val, 8)]) := by
    intro w p n member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl,rfl⟩
    exact e.stackReadable i
  have noData (pc : Addr) : grant rights (pc, []) := fun _ _ _ h => (List.not_mem_nil h).elim
  have a6 : Step rights base t a (wrapperAccess base s 6) := by
    apply atSite 6 code image f.running p6 r6 _ (onlyRead 1 _)
    change (t.rip, [(false,t.regs.rsp + 0#64 + 0#64,8)]) = (site base 6, [(false,slot s 1,8)])
    rw [p6, f.sp, BitVec.add_zero, local_slot s 0]
  have a7 : Step rights base a b (wrapperAccess base s 7) := by
    apply atSite 7 code ai h6.2.2.2 p7 r7 _ (onlyRead 2 _)
    change (a.rip, [(false,a.regs.rsp + 0#64 + 8#64,8)]) = (site base 7, [(false,slot s 2,8)])
    rw [p7, aSP, BitVec.add_zero, local_slot s 1]
  have a8 : Step rights base b c (wrapperAccess base s 8) :=
    atSite 8 code bi h7.2.2.2 p8 r8 (by change (b.rip, []) = _; rw [p8]; rfl) (noData _)
  have a9 : Step rights base c d (wrapperAccess base s 9) :=
    atSite 9 code ci h8.2.2.2 p9 r9 (by change (c.rip, []) = _; rw [p9]; rfl) (noData _)
  have a10 : Step rights base d u (wrapperAccess base s 10) := by
    apply atSite 10 code di h9.2.2.2 p10 r10
    · change (d.rip,[(true,d.regs.rsp - 8#64,8)]) = _
      rw [p10,readySP]
      rfl
    · intro w p n member
      change (w,p,n) ∈ [(true,slot s 0,8)] at member
      simp only [List.mem_singleton, Prod.mk.injEq] at member
      rcases member with ⟨rfl,rfl,rfl⟩
      exact e.stackWritable 0
  refine ⟨u, .next a6 (.next a7 (.next a8 (.next a9 (.next a10 (.done _))))),
    h10.1, h10.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h10.2.1]
  · rw [h10.2.1, h9.1, h8.1, h7.1, h6.1]
    rfl
  · rw [h10.2.1, h9.1, h8.1]
    rfl
  · rw [h10.2.1, h9.1]
    rfl
  · rw [h10.2.2.1, h9.2.1, h8.2.1, h7.2.1, h6.2.1, f.memory]
    rfl

private theorem topic_index_nat {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) :
    (topicIndexAddr s).toNat = (queryAddr s).toNat + 8 := by
  have room : (queryAddr s).toNat + 16 ≤ 2^64 := e.layout.partialFlags.querySpan
  unfold topicIndexAddr
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by change (queryAddr s).toNat + 8 < 2^64; omega)

private theorem topicReturn_apart (base : Addr) :
    ∀ off ∈ TopicAt.X86_64.offsets,
      topicResume base ≠ topicEntry base + BitVec.ofNat 64 off := by
  intro off h hit
  have bound : ∀ off ∈ TopicAt.X86_64.offsets, off < 22992 := by decide +kernel
  have fits := bound off h
  change base + 51#64 = base - 22992#64 + BitVec.ofNat 64 off at hit
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at hit
  have moved := congrArg (fun v => 22992#64 + v) ((BitVec.add_right_inj base).mp hit)
  change 23043#64 = 22992#64 + (-22992#64 + BitVec.ofNat 64 off) at moved
  rw [← BitVec.add_assoc, show 22992#64 + (-22992#64) = 0#64 by rfl, BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  change 23043 = off % 2^64 at n
  rw [Nat.mod_eq_of_lt (by omega : off < 2^64)] at n
  change 23043 = off at n
  omega

theorem topicBoundary {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (r : TopicReady base s t) : TopicAt.X86_64.Entry (topicEntry base) t := by
  have hdr : 2008 ≤ (input s).bytes := e.layout.topicHeader
  have amount (n : Nat) (h : n + 8 ≤ 2008) : n + 8 ≤ (input s).bytes := Nat.le_trans h hdr
  have stateMem := topic_agree base s e.stateFrame
  have queryMem := topic_agree base s e.queryFrame
  have size : TopicAt.X86_64.stateSize t = (input s).bytes := by
    unfold TopicAt.X86_64.stateSize
    rw [r.state, r.memory]
    have value := read_subspan stateMem (amount 0 (by decide))
    change (topicMemory base s).readSize .q (stateAddr s + 0#64) =
      s.mem.readSize .q (stateAddr s + 0#64) at value
    rw [BitVec.add_zero] at value
    exact congrArg BitVec.toNat value
  have start : TopicAt.X86_64.tableStart t = (input s).topicTable := by
    unfold TopicAt.X86_64.tableStart TopicAt.X86_64.tableField
    rw [r.state, r.memory]
    exact read_subspan stateMem (amount TopicAt.topicOffsetField (by decide))
  have count : TopicAt.X86_64.tableCount t = (input s).topicCount.toNat := by
    unfold TopicAt.X86_64.tableCount TopicAt.X86_64.tableField
    rw [r.state, r.memory, BitVec.add_assoc]
    exact congrArg BitVec.toNat (read_subspan stateMem (amount 1352 (by decide)))
  have index : TopicAt.X86_64.indexValue t = (input s).topic := by
    unfold TopicAt.X86_64.indexValue
    rw [r.query, r.memory]
    exact read_subspan queryMem (by decide : 8 + 8 ≤ 16)
  have resume : t.mem.readSize .q t.regs.rsp = topicResume base := by
    rw [r.memory, r.sp]
    exact readSize_writeSize_q _ _ _
  have aligned : t.regs.rsp.toNat % 16 = 8 := by
    rw [r.sp]
    change (slot s (0 : Fin 7).val).toNat % 16 = 8
    rw [slot_nat e 0]
    change (s.regs.rsp.toNat - 48) % 16 = 8
    have := e.stackExtent.1
    have := e.stackAligned
    omega
  constructor
  · rw [r.memory]
    have same := topic_agree base s (fun a text stack => e.frameTopic a stack text)
    unfold TopicAt.X86_64.ImageLoaded TopicAt.X86_64.memoryImage at *
    refine Eq.trans ?_ e.topicImage
    apply List.map_congr_left
    intro i inside
    rw [same _ ⟨i, List.mem_range.mp inside, rfl⟩]
  · exact r.running
  · exact r.pc
  · rw [size,start,count]
    exact e.layout.topics
  · rw [index,count]
    exact e.layout.topicIndex
  · rw [size,r.state]
    exact e.layout.partialFlags.stateSpan
  · rw [size,r.state]
    exact e.stateCanonical
  · rw [r.query, topic_index_nat e]
    have h : (queryAddr s).toNat + 16 ≤ 2^64 := e.layout.partialFlags.querySpan
    omega
  · rw [r.output]
    exact slot_extent e 5
  · rw [r.state,r.query,r.output,topic_index_nat e]
    have h : (queryAddr s).toNat % 8 = 0 := e.layout.partialFlags.queryAligned
    exact ⟨e.layout.partialFlags.stateAligned, by omega, slot_align e 5⟩
  · unfold TopicAt.X86_64.tableField
    rw [r.state]
    intro i
    have bound := i.isLt
    have fits : TopicAt.topicOffsetField + i.val < (input s).bytes := by
      unfold TopicAt.topicOffsetField
      omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.stateCanonical _ fits
  · rw [r.query]
    intro i
    change canonical (queryAddr s + 8#64 + BitVec.ofNat 64 i.val) = true
    rw [BitVec.add_assoc]
    change canonical (queryAddr s + (BitVec.ofNat 64 8 + BitVec.ofNat 64 i.val)) = true
    rw [← BitVec.ofNat_add]
    exact e.queryCanonical ⟨8 + i.val, by have := i.isLt; omega⟩
  · rw [r.output]
    intro i
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.stackCanonical ⟨40 + i.val, by have := i.isLt; omega⟩
  · rw [r.sp]
    intro i
    change canonical (frame s + 0#64 + BitVec.ofNat 64 i.val) = true
    rw [BitVec.add_zero]
    exact e.stackCanonical ⟨i.val, by have := i.isLt; omega⟩
  · exact aligned
  · unfold TopicAt.X86_64.InState
    rw [r.state, r.query, r.output, size]
    intro a ⟨i, value⟩ member
    have frameByte := slot_frame s 5 (by decide) ⟨i.val,i.isLt,value⟩
    rcases member with ⟨j, bound, state⟩ | ⟨j, query⟩
    · exact e.stateFrame a ⟨j,bound,state⟩ frameByte
    · exact e.queryFrame a (subspan (offset := 8) (size := 8) (by decide)
        ⟨j.val,j.isLt,query⟩) frameByte
  · rw [r.output, r.sp]
    intro i j h
    exact slot_disjoint (i := 5) (j := 0) (by decide) _
      ⟨i.val,i.isLt,rfl⟩ ⟨j.val,j.isLt,h⟩
  · rw [r.output]
    intro i j h
    exact e.frameTopic _ (slot_frame s 5 (by decide) ⟨i.val,i.isLt,rfl⟩) ⟨j.val,j.isLt,h⟩
  · rw [resume]
    exact e.resumeCanonical.2
  · rw [resume]
    exact topicReturn_apart base

def topicOffset (s : Cpu) : Addr :=
  BitVec.ofNat 64 (TopicAt.slotOffset (input s).topicTable.toNat (input s).topic.toNat)

theorem returnsTopic {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (r : TopicReady base s t) :
    ∃ u, Retires rights base
        (TopicAt.X86_64.path.map (TopicAt.X86_64.eventAt (topicEntry base) (topicIndexAddr s)
          (PartialFlags.offset (stateAddr s) TopicAt.topicOffsetField) (slot s 5) (slot s 0))) t u ∧
      u.rip = topicResume base ∧ u.ms = none ∧ u.regs.rsp = localStack s ∧
      u.mem = savedMemory base s ∧ ambient u = ambient t ∧
      (∀ reg : GPR, reg ∉ ([.rax,.rsp] : List GPR) → u.regs.get reg = t.regs.get reg) := by
  have trace : TopicAt.X86_64.callTrace (topicEntry base) t = TopicAt.X86_64.path.map
      (TopicAt.X86_64.eventAt (topicEntry base) (topicIndexAddr s)
        (PartialFlags.offset (stateAddr s) TopicAt.topicOffsetField) (slot s 5) (slot s 0)) := by
    unfold TopicAt.X86_64.callTrace TopicAt.X86_64.tableField
    rw [r.state,r.query,r.output,r.sp]
    rfl
  have grants : ∀ ev ∈ TopicAt.X86_64.callTrace (topicEntry base) t, grant rights ev := by
    rw [trace]
    intro ev member w a n seen
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    unfold TopicAt.X86_64.eventAt at seen
    dsimp only at seen
    split at seen
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.queryReadable 8 8 (by decide)
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      have h : 2008 ≤ (input s).bytes := e.layout.topicHeader
      exact e.stateReadable _ 8 (Nat.le_trans (by decide : TopicAt.topicOffsetField + 8 ≤ 2008) h)
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.stackWritable 5
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.stackReadable 0
    · exact (List.not_mem_nil seen).elim
  have code (j : Fin TopicAt.X86_64.image.length) :
      rights.execute (topicEntry base + BitVec.ofNat 64 j.val) 1 :=
    e.executable _ (.inr (.inr ⟨j.val,j.isLt,rfl⟩))
  obtain ⟨u, retired, live, rip, sp, mem, air, regs⟩ := callTopic (topicBoundary e r) grants code
  rw [trace] at retired
  refine ⟨u,retired,?_,live,?_,?_,air,regs⟩
  · rw [rip,r.memory,r.sp]
    exact readSize_writeSize_q _ _ _
  · rw [sp,r.sp,← nested_slot]
    exact BitVec.sub_add_cancel (localStack s) 8#64
  · have hdr : 2008 ≤ (input s).bytes := e.layout.topicHeader
    have table : TopicAt.X86_64.tableStart t = (input s).topicTable := by
      unfold TopicAt.X86_64.tableStart TopicAt.X86_64.tableField
      rw [r.state,r.memory]
      exact read_subspan (topic_agree base s e.stateFrame)
        (Nat.le_trans (by decide : TopicAt.topicOffsetField + 8 ≤ 2008) hdr)
    have index : TopicAt.X86_64.indexValue t = (input s).topic := by
      unfold TopicAt.X86_64.indexValue
      rw [r.query,r.memory]
      exact read_subspan (topic_agree base s e.queryFrame) (by decide : 8 + 8 ≤ 16)
    rw [mem,TopicAt.X86_64.referenceMemory,r.output,r.memory,TopicAt.X86_64.resultOffset,table,index]
    rfl

end Libp2p.SendsPartial.X86_64
