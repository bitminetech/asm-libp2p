import Proofs.GossipInReadyX86_64Boundary

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64 (reload spill call_effect)
open MplexHeader.X86_64.Memory (Agree)
open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

structure StreamReturned (base : Addr) (s u : Cpu) : Prop where
  pc : u.rip = streamResume base
  running : u.ms = none
  sp : u.regs.rsp = localStack s
  memory : u.mem = streamMemory base s

theorem streamStateWord (base : Addr) (s : Cpu) :
    (streamMemory base s).readSize .q (slot s 1) = stateAddr s :=
  frame_read base s 4 [] [(2, queryAddr s), (0, streamResume base), (3, (input s).streamIndex)]
    1 (stateAddr s) rfl (by simp)

theorem streamQueryWord (base : Addr) (s : Cpu) :
    (streamMemory base s).readSize .q (slot s 2) = queryAddr s :=
  frame_read base s 4 [(1, stateAddr s)] [(0, streamResume base), (3, (input s).streamIndex)]
    2 (queryAddr s) rfl (by simp)

theorem indexed_address (s : Cpu) :
    stateAddr s + (input s).streamOffset + 56#64 = streamFieldAddress s := by
  unfold streamFieldAddress address streamPeerField
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem leaSlot (s : Cpu) (live : s.ms = none) (reg : GPR) (d : Addr) :
    let t := step ⟨.lea .q reg {base := some .rsp, disp := d}, 5⟩ s
    t.regs = s.regs.set reg (s.regs.rsp + d) ∧ t.mem = s.mem ∧
    t.rip = s.rip + 5#64 ∧ t.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

private theorem readPeerOffset (s : Cpu) (live : s.ms = none) :
    let t := step instructions[7]! s
    t.regs = s.regs.set .rax (s.mem.readSize .q s.regs.rax) ∧ t.mem = s.mem ∧
    t.rip = s.rip + 3#64 ∧ t.ms = none := by
  simp [instructions, sites, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Scale.toVal, Value.trunc, Value.writeView, Size.mask]

private theorem readStreamPeer (s : Cpu) (live : s.ms = none) :
    let t := step instructions[8]! s
    t.regs = s.regs.set .rax (s.mem.readSize .q (s.regs.rdi + s.regs.rax + 56#64)) ∧
    t.mem = s.mem ∧ t.rip = s.rip + 5#64 ∧ t.ms = none := by
  simp [instructions, sites, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Scale.toVal, Value.trunc, Value.writeView, Size.mask]

theorem wrapper_code {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s)
    (p : Addr) (inside : Span base image.length p) : rights.execute p 1 := e.executable p (.inl inside)

theorem wrapper_loaded {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) (i : Nat) :
    HasImage base (stageMemory base s i) :=
  image_agree (frame_agree base s i (fun a pc stack => e.frameImage a stack pc)) e.wrapperImage

theorem readGrant {rights : Rights} {pc a : Addr} (h : rights.read a 8) :
    grant rights (pc, [(false, a, 8)]) := by
  intro w p n hi
  simp only [List.mem_singleton, Prod.mk.injEq] at hi
  rcases hi with ⟨rfl,rfl,rfl⟩
  exact h

theorem writeGrant {rights : Rights} {pc a : Addr} (h : rights.write a 8) :
    grant rights (pc, [(true, a, 8)]) := by
  intro w p n hi
  simp only [List.mem_singleton, Prod.mk.injEq] at hi
  rcases hi with ⟨rfl,rfl,rfl⟩
  exact h

theorem noData (rights : Rights) (pc : Addr) : grant rights (pc, []) :=
  fun _ _ _ h => (List.not_mem_nil h).elim

theorem bridge_run {rights : Rights} {base : Addr} {s u : Cpu} (e : Entry rights base s)
    (f : StreamReturned base s u) :
    ∃ v, Retires rights base ([5,6,7,8,9,10,11,12].map (wrapperAccess base s)) u v ∧
      PeerReady base s v := by
  generalize r5 : step instructions[5]! u = a
  have h5 : a.regs = u.regs.set .rdi (stateAddr s) ∧ a.mem = u.mem ∧ a.rip = u.rip + 4#64 ∧ a.ms = none := by
    rw [← r5]
    have h := reload u f.running .rdi 0 4
    have loc : localStack s + 0 = slot s 1 := local_slot s 0
    dsimp only at h
    rw [f.sp, f.memory, loc, streamStateWord] at h
    rw [f.memory]
    exact h
  have aSP : a.regs.rsp = localStack s := by rw [h5.1]; exact f.sp
  generalize r6 : step instructions[6]! a = b
  have h6 : b.regs = a.regs.set .rax (queryAddr s) ∧ b.mem = a.mem ∧ b.rip = a.rip + 5#64 ∧ b.ms = none := by
    rw [← r6]
    have h := reload a h5.2.2.2 .rax 8 5
    have loc : localStack s + 8 = slot s 2 := local_slot s 1
    dsimp only at h
    rw [aSP, h5.2.1, f.memory, loc, streamQueryWord] at h
    rw [h5.2.1, f.memory]
    exact h
  have bQuery : b.regs.rax = queryAddr s := by rw [h6.1]; rfl
  have bSP : b.regs.rsp = localStack s := by rw [h6.1]; exact aSP
  generalize r7 : step instructions[7]! b = c
  have h7 : c.regs = b.regs.set .rax (input s).streamOffset ∧ c.mem = b.mem ∧ c.rip = b.rip + 3#64 ∧ c.ms = none := by
    rw [← r7]
    have h := readPeerOffset b h6.2.2.2
    dsimp only at h
    have read : b.mem.readSize .q b.regs.rax = (input s).streamOffset := by
      rw [bQuery, h6.2.1, h5.2.1, f.memory]
      exact (frame_agree base s 4 e.queryFrame).readWord
    rw [read] at h
    exact h
  have cArgs : c.regs.rdi = stateAddr s ∧ c.regs.rax = (input s).streamOffset := by
    rw [h7.1, h6.1, h5.1]
    exact ⟨rfl, rfl⟩
  generalize r8 : step instructions[8]! c = d
  have h8 : d.regs = c.regs.set .rax (input s).peerIndex ∧ d.mem = c.mem ∧ d.rip = c.rip + 5#64 ∧ d.ms = none := by
    rw [← r8]
    have h := readStreamPeer c h7.2.2.2
    dsimp only at h
    have read : c.mem.readSize .q (c.regs.rdi + c.regs.rax + 56#64) = (input s).peerIndex := by
      rw [cArgs.1, cArgs.2, indexed_address, h7.2.1, h6.2.1, h5.2.1, f.memory]
      exact read_subspan (frame_agree base s 4 e.stateFrame) (streamPeerWithin e.layout)
    rw [read] at h
    exact h
  have dSP : d.regs.rsp = localStack s := by rw [h8.1, h7.1]; exact bSP
  generalize r9 : step instructions[9]! d = k
  have h9 : k.mem = d.mem.writeSize .q (slot s 4) (input s).peerIndex ∧ k.regs = d.regs ∧
      k.rip = d.rip + 5#64 ∧ k.ms = none := by
    rw [← r9]
    have h := spill d h8.2.2.2 .rax 24 5
    have arg : d.regs.get .rax = (input s).peerIndex := by rw [h8.1]; rfl
    simpa [dSP, arg, ← local_slot s 3] using h
  have kSP : k.regs.rsp = localStack s := by rw [h9.2.1]; exact dSP
  generalize r10 : step instructions[10]! k = g
  have h10 : g.regs = k.regs.set .rsi (slot s 4) ∧ g.mem = k.mem ∧
      g.rip = k.rip + 5#64 ∧ g.ms = none := by
    rw [← r10]
    simpa [kSP, ← local_slot s 3] using leaSlot k h9.2.2.2 .rsi 24
  generalize r11 : step instructions[11]! g = j
  have h11 : j.regs = g.regs.set .rdx (slot s 5) ∧ j.mem = g.mem ∧
      j.rip = g.rip + 5#64 ∧ j.ms = none := by
    rw [← r11]
    have gSP : g.regs.rsp = localStack s := by rw [h10.1]; exact kSP
    simpa [gSP, ← local_slot s 4] using leaSlot g h10.2.2.2 .rdx 32
  have resume : j.rip + 5#64 = peerResume base := by
    rw [h11.2.2.1, h10.2.2.1, h9.2.2.1, h8.2.2.1, h7.2.2.1, h6.2.2.1, h5.2.2.1, f.pc]
    simp [peerResume, streamResume, BitVec.add_assoc]
  have push : j.regs.rsp - 8#64 = slot s 0 := by
    rw [h11.1, h10.1]
    change k.regs.rsp - 8#64 = _
    rw [kSP, nested_slot]
  have target : canonical (j.rip + 5#64 + (-9836#64)) = true := by
    rw [resume, peer_target]
    exact e.peerCanonical
  generalize r12 : step instructions[12]! j = v
  have h12 : v.rip = peerEntry base ∧ v.regs = {j.regs with rsp := slot s 0} ∧
      v.mem = j.mem.writeSize .q (slot s 0) (peerResume base) ∧ v.ms = none := by
    rw [← r12]
    simpa only [resume, push, peer_target] using call_effect j h11.2.2.2 (-9836#64) target
  have p5 : u.rip = site base 5 := f.pc
  have p6 : a.rip = site base 6 := by
    rw [h5.2.2.1, p5]
    simp [site, offsets, BitVec.add_assoc]
  have p7 : b.rip = site base 7 := by
    rw [h6.2.2.1, p6]
    simp [site, offsets, BitVec.add_assoc]
  have p8 : c.rip = site base 8 := by
    rw [h7.2.2.1, p7]
    simp [site, offsets, BitVec.add_assoc]
  have p9 : d.rip = site base 9 := by
    rw [h8.2.2.1, p8]
    simp [site, offsets, BitVec.add_assoc]
  have p10 : k.rip = site base 10 := by
    rw [h9.2.2.1, p9]
    simp [site, offsets, BitVec.add_assoc]
  have p11 : g.rip = site base 11 := by
    rw [h10.2.2.1, p10]
    simp [site, offsets, BitVec.add_assoc]
  have p12 : j.rip = site base 12 := by
    rw [h11.2.2.1, p11]
    simp [site, offsets, BitVec.add_assoc]
  have img0 : HasImage base u.mem := f.memory ▸ wrapper_loaded e 4
  have img1 : HasImage base a.mem := h5.2.1 ▸ img0
  have img2 : HasImage base b.mem := h6.2.1 ▸ img1
  have img3 : HasImage base c.mem := h7.2.1 ▸ img2
  have img4 : HasImage base d.mem := h8.2.1 ▸ img3
  have mem5 : k.mem = stageMemory base s 5 := by
    rw [h9.1,h8.2.1,h7.2.1,h6.2.1,h5.2.1,f.memory]
    rfl
  have img5 : HasImage base k.mem := mem5 ▸ wrapper_loaded e 5
  have img6 : HasImage base g.mem := h10.2.1 ▸ img5
  have img7 : HasImage base j.mem := h11.2.1 ▸ img6
  have readQuery : rights.read (queryAddr s) 8 := by simpa [address] using e.queryReadable 0 8 (by decide)
  have edge5 : Step rights base u a (wrapperAccess base s 5) := by
    apply atSite 5 (wrapper_code e) img0 f.running p5 r5 _ (readGrant (e.stackReadable 1))
    change (u.rip, [(false,u.regs.rsp + 0#64 + 0#64,8)]) = _
    rw [p5, f.sp, BitVec.add_zero, local_slot s 0]
    rfl
  have edge6 : Step rights base a b (wrapperAccess base s 6) := by
    apply atSite 6 (wrapper_code e) img1 h5.2.2.2 p6 r6 _ (readGrant (e.stackReadable 2))
    change (a.rip, [(false,a.regs.rsp + 0#64 + 8#64,8)]) = _
    rw [p6, aSP, BitVec.add_zero, local_slot s 1]
    rfl
  have edge7 : Step rights base b c (wrapperAccess base s 7) := by
    apply atSite 7 (wrapper_code e) img2 h6.2.2.2 p7 r7 _ (readGrant readQuery)
    change (b.rip, [(false,b.regs.rax + 0#64 + 0#64,8)]) = _
    simp only [p7, bQuery, BitVec.add_zero]
  have edge8 : Step rights base c d (wrapperAccess base s 8) := by
    apply atSite 8 (wrapper_code e) img3 h7.2.2.2 p8 r8 _
      (readGrant (e.stateReadable _ _ (streamPeerWithin e.layout)))
    change (c.rip, [(false,c.regs.rdi + c.regs.rax * 1#64 + 56#64,8)]) = _
    rw [p8, cArgs.1, cArgs.2, BitVec.mul_one, indexed_address]
    rfl
  have edge9 : Step rights base d k (wrapperAccess base s 9) := by
    apply atSite 9 (wrapper_code e) img4 h8.2.2.2 p9 r9 _ (writeGrant (e.stackWritable 4))
    change (d.rip, [(true,d.regs.rsp + 0#64 + 24#64,8)]) = _
    rw [p9, dSP, BitVec.add_zero, local_slot s 3]
    rfl
  have edge10 : Step rights base k g (wrapperAccess base s 10) :=
    atSite 10 (wrapper_code e) img5 h9.2.2.2 p10 r10
      (by change (k.rip, []) = _; rw [p10]; rfl) (noData _ _)
  have edge11 : Step rights base g j (wrapperAccess base s 11) :=
    atSite 11 (wrapper_code e) img6 h10.2.2.2 p11 r11
      (by change (g.rip, []) = _; rw [p11]; rfl) (noData _ _)
  have edge12 : Step rights base j v (wrapperAccess base s 12) := by
    apply atSite 12 (wrapper_code e) img7 h11.2.2.2 p12 r12 _ (writeGrant (e.stackWritable 0))
    change (j.rip,[(true,j.regs.rsp - 8#64,8)]) = _
    rw [p12,push]
    rfl
  refine ⟨v, .next edge5 (.next edge6 (.next edge7 (.next edge8 (.next edge9
    (.next edge10 (.next edge11 (.next edge12 (.done _)))))))), ?_⟩
  · refine ⟨h12.1, h12.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h12.2.1]
    · rw [h12.2.1,h11.1,h10.1,h9.2.1,h8.1,h7.1,h6.1,h5.1]
      rfl
    · rw [h12.2.1,h11.1,h10.1]
      rfl
    · rw [h12.2.1,h11.1]
      rfl
    · rw [h12.2.2.1,h11.2.1,h10.2.1,mem5]
      rfl

end Libp2p.GossipInReady.X86_64
