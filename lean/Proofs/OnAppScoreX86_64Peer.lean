import Proofs.OnAppScoreX86_64Setup
import Proofs.PeerX86_64Equal

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Disjoint Span subspan)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

omit placement peerPlacement in
theorem output_from_stack (s : Cpu) : output s = stack s + 152#64 :=
  frame_from_stack s 48

omit placement peerPlacement in
theorem stack_child (s : Cpu) : childSP s - 96#64 = stack s := by
  rw [child_from_stack]
  bv_omega

omit placement peerPlacement in
theorem child_extent (s : Cpu) (h : 160 ≤ s.regs.rsp.toNat) :
    (childSP s).toNat = s.regs.rsp.toNat - 64 := by
  unfold childSP
  rw [BitVec.toNat_sub_of_le (by
    change 64 ≤ s.regs.rsp.toNat
    omega)]
  rfl

theorem compose_peer {base s extent g} (e : Entry base s extent g) :
    Peer.X86_64.Entry (leaf base) (ready base s) extent g := by
  let t := ready base s
  have childFrame : Peer.X86_64.privateStack t = stack s := stack_child s
  have resume : t.mem.readSize .q t.regs.rsp = base + 24 :=
    readSize_writeSize_q _ _ _
  have outputPos := output_from_stack s
  have outputStack {a} (inOut : Span t.regs.rdx 8 a) : Span (stack s) 168 a := by
    change Span (output s) 8 a at inOut
    rw [outputPos] at inOut
    exact subspan (offset := 152) (by decide) inOut
  have childStack {a} (inFrame : Span (Peer.X86_64.privateStack t) 104 a) : Span (stack s) 168 a := by
    rw [childFrame] at inFrame
    rcases inFrame with ⟨i,hi,eq⟩
    exact ⟨i,by omega,eq⟩
  have stateSame := before_agree base s e.stateStack
  have headers : ∀ i, i + 8 ≤ extent → header t i = header s i := by
    intro i bound
    exact Agree.readWord (fun a region => stateSame a (subspan (offset := i) bound region))
  have headerEnd := e.valid.startAfterHeader
  have tableEnd := e.valid.inState
  have sp := child_extent s e.stackExtent.1
  have stackAlign : (childSP s).toNat % 16 = 8 := by
    rw [sp]
    have := e.alignedStack
    have := e.stackExtent.1
    omega
  have outAlign : (output s).toNat % 8 = 0 := by
    have noWrap : 8 ≤ s.regs.rsp.toNat := by have := e.stackExtent.1; omega
    have out : output s = s.regs.rsp - 8#64 := by unfold output frame; bv_omega
    rw [out, BitVec.toNat_sub_of_le (by exact noWrap)]
    change (s.regs.rsp.toNat - 8) % 8 = 0
    have := e.alignedStack
    omega
  have outFits : (output s).toNat + 8 ≤ 2^64 := by
    have out : output s = s.regs.rsp - 8#64 := by unfold output frame; bv_omega
    have noWrap : 8 ≤ s.regs.rsp.toNat := by have := e.stackExtent.1; omega
    rw [out, BitVec.toNat_sub_of_le (by exact noWrap)]
    have := e.stackExtent.2
    change s.regs.rsp.toNat - 8 + 8 ≤ 2^64
    omega
  have outChild : Disjoint t.regs.rdx 8 (Peer.X86_64.privateStack t) 104 := by
    rw [childFrame]
    change Disjoint (output s) 8 (stack s) 104
    rw [outputPos]
    have apart := MplexHeader.partition (base := stack s) (left := 152) (right := 8) (by decide)
    intro a out ⟨i,hi,eq⟩
    exact apart a ⟨i,by omega,eq⟩ out
  have slotLoaded : Slot.X86_64.ImageLoaded (Peer.X86_64.leaf (leaf base)) (before base s) := by
    have agree := before_agree base s e.slotStack
    unfold Slot.X86_64.ImageLoaded Slot.X86_64.memoryImage at *
    refine Eq.trans ?_ e.slot
    apply List.map_congr_left
    intro i member
    rw [agree _ ⟨i,List.mem_range.mp member,rfl⟩]
  refine
    { valid := e.valid
      wrapper := Peer.X86_64.image_agree (before_agree base s e.peerStack) e.peer
      callee := slotLoaded
      running := (checked_setup e).2
      entryPC := rfl
      alignedStack := stackAlign
      stateAligned := e.alignedState
      inputAligned := e.alignedInput
      outputAligned := outAlign
      stateExtent := e.stateExtent
      inputExtent := ?_
      outputExtent := outFits
      frameExtent := ?_
      stateReadable := e.stateAccess
      inputReadable := fun i => e.inputAccess ⟨i.val, by have := i.isLt; omega⟩
      outputWritable := ?_
      frameAccessible := ?_
      calleePC := e.slotPC
      joinPC := e.peerJoin
      resumePC := e.peerResume
      returnPC := resume.symm ▸ e.resumePC
      startWord := (headers 1328 (by omega)).trans e.startWord
      countWord := (headers 1336 (by omega)).trans e.countWord
      leafSkipCanonical := e.slotSkip
      stateFrame := fun a data stk => e.stateStack a data (childStack stk)
      inputFrame := fun a ⟨i,hi,eq⟩ stk => e.inputStack a ⟨i,by omega,eq⟩ (childStack stk)
      outputFrame := outChild
      inputState := fun a ⟨i,hi,eq⟩ data => e.inputState a ⟨i,by omega,eq⟩ data
      outputState := fun a out data => e.stateStack a data (outputStack out)
      outputInput := fun a out ⟨i,hi,eq⟩ => e.inputStack a ⟨i,by omega,eq⟩ (outputStack out)
      wrapperFrame := fun a code stk => e.peerStack a code (childStack stk)
      calleeFrame := fun a code stk => e.slotStack a code (childStack stk)
      outputWrapper := fun a out code => e.peerStack a code (outputStack out)
      outputCallee := fun a out code => e.slotStack a code (outputStack out)
      codeSeparate := e.peerSlot
      returnOutside := ?_ }
  · have h := e.inputExtent
    change (input s).toNat + 8 ≤ 2^64
    omega
  · change 96 ≤ (childSP s).toNat ∧ (childSP s).toNat + 8 ≤ 2^64
    rw [sp]
    have h := e.stackExtent
    omega
  · intro i
    change canonical (output s + BitVec.ofNat 64 i.val) = true
    rw [outputPos, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.stackAccess ⟨152 + i.val, by have := i.isLt; omega⟩
  · intro i
    rw [childFrame]
    exact e.stackAccess ⟨i.val, by have := i.isLt; omega⟩
  · rw [resume]
    have outer : Span base image.length (base + 24) := ⟨24,show 24 < 59 by decide,rfl⟩
    exact ⟨fun inside => e.codePeer _ outer inside, fun inside => e.codeSlot _ outer inside⟩

omit peerPlacement in
def peerMemory (base : Val) (s : Cpu) (g : Peer.Geometry) : Mem :=
  Peer.X86_64.returnMemory (leaf base) (ready base s) g

omit peerPlacement in
theorem peer_agree (base : Val) (s : Cpu) (g : Peer.Geometry) {p n}
    (apart : Disjoint p n (stack s) 168) : Agree (peerMemory base s g) s.mem p n := by
  unfold peerMemory
  have inner : Disjoint p n (Peer.X86_64.privateStack (ready base s)) 104 := by
    change Disjoint p n (childSP s - 96#64) 104
    rw [stack_child]
    exact fun a area ⟨i,hi,eq⟩ => apart a area ⟨i,by omega,eq⟩
  have out : Disjoint p n (ready base s).regs.rdx 8 := by
    change Disjoint p n (output s) 8
    rw [output_from_stack]
    exact fun a area atOut => apart a area (subspan (offset := 152) (by decide) atOut)
  have child := Peer.X86_64.return_agree (base := leaf base) (g := g) inner out
  exact fun a region => (child a region).trans (before_agree base s apart a region)

theorem ready_result {base s extent g} (e : Entry base s extent g) :
    Peer.X86_64.result (ready base s) g = result s g := by
  have inputSame : Agree (before base s) s.mem (input s) 8 :=
    before_agree base s (fun a ⟨i,hi,eq⟩ stack => e.inputStack a ⟨i,by omega,eq⟩ stack)
  have stateSame := before_agree base s e.stateStack
  change BitVec.ofNat 64 (Peer.lookup g (header (ready base s))
    ((before base s).readSize .q (input s))) = _
  rw [inputSame.readWord, result]
  apply congrArg (BitVec.ofNat 64)
  change Peer.lookup g (header (ready base s)) (handle s) = Peer.lookup g (header s) (handle s)
  unfold Peer.lookup
  dsimp only
  by_cases range : Slot.Handle.index (handle s) < g.count
  · rw [if_pos range, if_pos range]
    have fit := (Slot.record_range (Peer.slotTable g) (Peer.valid_slot e.valid) range).2.2.1
    have same : header (ready base s) (g.start + Slot.Handle.index (handle s) * Peer.stride) =
        header s (g.start + Slot.Handle.index (handle s) * Peer.stride) :=
      Agree.readWord (fun a region => stateSame a (subspan fit region))
    rw [same]
  · rw [if_neg range, if_neg range]

theorem output_read {base s extent g} (e : Entry base s extent g) :
    (peerMemory base s g).readSize .q (output s) = result s g := by
  change ((Peer.X86_64.leafMemory (leaf base) (ready base s) g).writeSize .q (output s)
    (Peer.X86_64.result (ready base s) g)).readSize .q (output s) = result s g
  rw [readSize_writeSize_q]
  exact ready_result e

theorem peer_loaded {base s extent g} (e : Entry base s extent g) :
    HasImage base (peerMemory base s g) :=
  image_agree (peer_agree base s g e.codeStack) e.loaded

end Libp2p.OnAppScore.X86_64
