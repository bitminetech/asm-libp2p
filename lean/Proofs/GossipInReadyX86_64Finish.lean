import Proofs.GossipInReadyX86_64Memory
import Proofs.GossipInReadyX86_64Steps

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

open MplexHeader.X86_64 (reload)

structure PeerReturned (base : Addr) (s u : Cpu) : Prop where
  pc : u.rip = peerResume base
  running : u.ms = none
  sp : u.regs.rsp = localStack s
  memory : u.mem = peerMemory base s

theorem suffix_run {rights base s u} (e : Entry rights base s) (r : PeerReturned base s u) :
    ∃ t, Retires rights base ([13,14,15,16,17,18,19,20].map (wrapperAccess base s)) u t ∧
      t.rip = callerReturn s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.regs.rax = status ∧ t.mem = finalMemory base s := by
  generalize r13 : step instructions[13]! u = a
  have h13 : a.regs = u.regs.set .rax (BitVec.ofNat 64 (input s).peerOffset) ∧
      a.mem = u.mem ∧ a.rip = u.rip + 5#64 ∧ a.ms = none := by
    rw [← r13]
    have h := reload u r.running .rax 32 5
    dsimp only at h
    have slotEq : localStack s + 32 = slot s 5 := local_slot s 4
    rw [r.sp, r.memory, slotEq, savedOffset] at h
    rw [r.memory]
    exact h
  have aSP : a.regs.rsp = localStack s := by rw [h13.1]; exact r.sp
  have aMem := h13.2.1.trans r.memory
  generalize r14 : step instructions[14]! a = b
  have h14 : b.regs = a.regs.set .rax (recordAddr s) ∧ b.mem = a.mem ∧
      b.rip = a.rip + 4#64 ∧ b.ms = none := by
    have h := addState a h13.2.2.2
    dsimp only at h
    have off : a.regs.rax = BitVec.ofNat 64 (input s).peerOffset := by rw [h13.1]; rfl
    rw [off, aSP, aMem, savedBase, BitVec.add_comm (BitVec.ofNat 64 (input s).peerOffset)] at h
    rw [← r14, aMem]
    exact h
  have bSP : b.regs.rsp = localStack s := by rw [h14.1]; exact aSP
  have bMem := h14.2.1.trans aMem
  generalize r15 : step instructions[15]! b = c
  have h15 : c.regs = b.regs.set .rcx (input s).streamIndex ∧ c.mem = b.mem ∧
      c.rip = b.rip + 5#64 ∧ c.ms = none := by
    have h := reload b h14.2.2.2 .rcx 16 5
    dsimp only at h
    have slotEq : localStack s + 16 = slot s 3 := local_slot s 2
    rw [bSP, bMem, slotEq, savedIndex] at h
    rw [← r15, bMem]
    exact h
  have cMem := h15.2.1.trans bMem
  have cAddr : c.regs.rax = recordAddr s := by rw [h15.1, h14.1]; rfl
  have idx : c.regs.rcx = (input s).streamIndex := by rw [h15.1]; rfl
  generalize r16 : step instructions[16]! c = d
  have h16 := storeStream c h15.2.2.2
  dsimp only at h16
  rw [r16, cMem, cAddr, inboundAddr, idx] at h16
  have dMem : d.mem = recorded base s := h16.1
  have dAddr : d.regs.rax = recordAddr s := by rw [h16.2.1]; exact cAddr
  generalize r17 : step instructions[17]! d = f
  have h17 := maskFlags d h16.2.2.2
  dsimp only at h17
  rw [r17, dAddr, flagsAddr, dMem, originalFlags e, ← finalForm] at h17
  generalize r18 : step instructions[18]! f = g
  have h18 := zeroStatus f h17.2.2.2
  dsimp only at h18
  rw [r18] at h18
  have gSP : g.regs.rsp = localStack s := by
    rw [h18.1, h17.2.1, h16.2.1, h15.1]; exact bSP
  generalize r19 : step instructions[19]! g = k
  have h19 : k.regs = {g.regs with rsp := s.regs.rsp} ∧ k.mem = g.mem ∧
      k.rip = g.rip + 4#64 ∧ k.ms = none := by
    rw [← r19]
    have h := MplexHeader.X86_64.add_effect g h18.2.2.2 .rsp (40#64)
    have plus : g.regs.rsp + 40#64 = s.regs.rsp := by rw [gSP]; exact BitVec.sub_add_cancel _ _
    simpa [Regs.set, Regs.get, plus] using h
  have kMem := h19.2.1.trans (h18.2.1.trans h17.1)
  have kSP : k.regs.rsp = s.regs.rsp := by rw [h19.1]
  have ret : k.mem.readSize .q k.regs.rsp = callerReturn s := by rw [kMem, kSP, returnWord e]
  generalize r20 : step instructions[20]! k = t
  have h20 : t.rip = callerReturn s ∧ t.mem = k.mem ∧
      t.regs = {k.regs with rsp := k.regs.rsp + 8} ∧ t.ms = none := by
    rw [← r20, ← ret]
    exact VarintPut.X86_64.return_effect k h19.2.2.2 (ret.symm ▸ e.returnCanonical)
  have p13 : u.rip = site base 13 := r.pc
  have p14 : a.rip = site base 14 := by
    rw [h13.2.2.1, p13, site, BitVec.add_assoc]; rfl
  have p15 : b.rip = site base 15 := by
    rw [h14.2.2.1, p14, site, BitVec.add_assoc]; rfl
  have p16 : c.rip = site base 16 := by
    rw [h15.2.2.1, p15, site, BitVec.add_assoc]; rfl
  have p17 : d.rip = site base 17 := by
    rw [h16.2.2.1, p16, site, BitVec.add_assoc]; rfl
  have p18 : f.rip = site base 18 := by
    rw [h17.2.2.1, p17, site, BitVec.add_assoc]; rfl
  have p19 : g.rip = site base 19 := by
    rw [h18.2.2.1, p18, site, BitVec.add_assoc]; rfl
  have p20 : k.rip = site base 20 := by
    rw [h19.2.2.1, p19, site, BitVec.add_assoc]; rfl
  have i13 : HasImage base u.mem := r.memory.symm ▸ wrapper_loaded e 7
  have i14 : HasImage base a.mem := h13.2.1.symm ▸ i13
  have i15 : HasImage base b.mem := h14.2.1.symm ▸ i14
  have i16 : HasImage base c.mem := h15.2.1.symm ▸ i15
  have i17 : HasImage base d.mem := dMem.symm ▸ recordedImage e
  have i18 : HasImage base f.mem := h17.1.symm ▸ finalImage e
  have i19 : HasImage base g.mem := h18.2.1.symm ▸ i18
  have i20 : HasImage base k.mem := kMem.symm ▸ finalImage e
  have edge13 : Step rights base u a (wrapperAccess base s 13) := by
    apply atSite 13 (wrapper_code e) i13 r.running p13 r13 _ (readGrant (e.stackReadable 5))
    change (u.rip, [(false,u.regs.rsp + 0#64 + 32#64,8)]) = _
    rw [p13, r.sp, BitVec.add_zero, show localStack s + 32#64 = slot s 5 from local_slot s 4]
    rfl
  have edge14 : Step rights base a b (wrapperAccess base s 14) := by
    apply atSite 14 (wrapper_code e) i14 h13.2.2.2 p14 r14 _ (readGrant (e.stackReadable 1))
    change (a.rip, [(false,a.regs.rsp + 0#64 + 0#64,8)]) = _
    rw [p14, aSP, BitVec.add_zero, show localStack s + 0#64 = slot s 1 from local_slot s 0]
    rfl
  have edge15 : Step rights base b c (wrapperAccess base s 15) := by
    apply atSite 15 (wrapper_code e) i15 h14.2.2.2 p15 r15 _ (readGrant (e.stackReadable 3))
    change (b.rip, [(false,b.regs.rsp + 0#64 + 16#64,8)]) = _
    rw [p15, bSP, BitVec.add_zero, show localStack s + 16#64 = slot s 3 from local_slot s 2]
    rfl
  have edge16 : Step rights base c d (wrapperAccess base s 16) := by
    apply atSite 16 (wrapper_code e) i16 h15.2.2.2 p16 r16 _ (writeGrant e.inboundWritable)
    change (c.rip, [(true,c.regs.rax + 0#64 + 88#64,8)]) = _
    rw [p16, cAddr, BitVec.add_zero, inboundAddr]
  have edge17 : Step rights base d f (wrapperAccess base s 17) := by
    apply atSite 17 (wrapper_code e) i17 h16.2.2.2 p17 r17
    · change (d.rip, [(false,d.regs.rax + 0#64 + 72#64,8),(true,d.regs.rax + 0#64 + 72#64,8)]) = _
      rw [p17, dAddr, BitVec.add_zero, flagsAddr]
      rfl
    · intro w addr n mem
      change (w, addr, n) ∈ [(false,(input s).flagsAddress,8),(true,(input s).flagsAddress,8)] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact e.stateReadable _ _ (peerFieldsWithin e.layout).1
      · exact e.flagsWritable
  have edge18 : Step rights base f g (wrapperAccess base s 18) :=
    atSite 18 (wrapper_code e) i18 h17.2.2.2 p18 r18
      (by change (f.rip, []) = _; rw [p18]; rfl) (noData _ _)
  have edge19 : Step rights base g k (wrapperAccess base s 19) :=
    atSite 19 (wrapper_code e) i19 h18.2.2.2 p19 r19
      (by change (g.rip, []) = _; rw [p19]; rfl) (noData _ _)
  have edge20 : Step rights base k t (wrapperAccess base s 20) := by
    apply atSite 20 (wrapper_code e) i20 h19.2.2.2 p20 r20 _ (readGrant (e.stackReadable 6))
    change (k.rip, [(false,k.regs.rsp,8)]) = _
    rw [p20, kSP, returnSlot]
    rfl
  refine ⟨t, .next edge13 (.next edge14 (.next edge15 (.next edge16 (.next edge17
    (.next edge18 (.next edge19 (.next edge20 (.done _)))))))), h20.1, h20.2.2.2, ?_, ?_,
    h20.2.1.trans kMem⟩
  · rw [h20.2.2.1, kSP]
  · rw [h20.2.2.1, h19.1, h18.1]; rfl

theorem execute {rights base s} (e : Entry rights base s) :
    ∃ t, Run rights base s t ∧ t.rip = callerReturn s ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = status ∧ t.mem = finalMemory base s := by
  obtain ⟨a, pre, pc, live, sp, state, query, output, memory⟩ := prefix_run e
  obtain ⟨b, first, pc, live, sp, mem, _, _⟩ := returnsStream e ⟨pc,live,sp,state,query,output,memory⟩
  obtain ⟨c, middle, ready⟩ := bridge_run e ⟨pc,live,sp,mem⟩
  obtain ⟨d, second, pc, live, sp, mem, _, _⟩ := returnsPeer e ready
  obtain ⟨t, tail, rest⟩ := suffix_run e ⟨pc,live,sp,mem⟩
  exact ⟨t, (((pre.append first).append middle).append second).append tail, rest⟩

end Libp2p.GossipInReady.X86_64
