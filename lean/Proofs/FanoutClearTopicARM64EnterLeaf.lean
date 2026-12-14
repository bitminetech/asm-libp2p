import Proofs.FanoutClearTopicARM64Bridge
import Proofs.FanoutClearTopicARM64Return

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def g (s t : State) (n : Nat) : Memory := writtenIndices s t.mem n

theorem stateWord {base : Addr} {s t : State} {n offset : Nat}
    (e : Entry base s) (h : Header base s t n) (fit : offset + 8 ≤ 2008) :
    (g s t n).read64 (address (input s).state offset) = s.mem.read64 (address (input s).state offset) := by
  have apart : Disjoint (input s).state (input s).bytes (frame s) 80 := fun a st stk => e.frameState a stk st
  exact ((indicesAgree t.mem n apart).subspan (Nat.le_trans fit (stateHeaderFits e.geometry))).read64.trans
    (loopWord e h fit)

theorem indexWord (s t : State) (n : Nat) :
    (g s t n).read64 (slot s 6) = BitVec.ofNat 64 n := by
  unfold g writtenIndices
  have apart : Disjoint (slot s 6) 8 (slot s 7) 8 := slotApart (by decide) (by decide)
  have agree := (show Agree (t.mem.write64 (slot s 6) (BitVec.ofNat 64 n))
      (t.mem.write64 (slot s 6) (BitVec.ofNat 64 n)) (slot s 6) 8 from fun _ _ => rfl).write64 (value := BitVec.ofNat 64 (input s).topic) apart
  exact agree.read64.trans (VarintLength.ARM64.read64_after_write64 _ _ _)

theorem topicWord (s t : State) (n : Nat) :
    (g s t n).read64 (slot s 7) = BitVec.ofNat 64 (input s).topic :=
  VarintLength.ARM64.read64_after_write64 _ _ _

theorem addrShift (s : State) (i : Nat) : slot s (i+1) = slot s i + 8 := by
  simp [slot, address, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem slotNat {s : State} (bound : 80 ≤ s.sp.toNat) {i : Nat} (inside : i < 9) :
    (slot s i).toNat = s.sp.toNat - 80 + 8*i := by
  have bits : 8*i < 2^64 := by omega
  have nowrap : (frame s).toNat + 8*i < 2^64 := by
    rw [frameNat s bound]
    have := s.sp.isLt
    omega
  simp only [slot, address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bits, Nat.mod_eq_of_lt nowrap,
    frameNat s bound]
  apply Nat.mod_eq_of_lt
  simpa [frameNat s bound] using nowrap

theorem callArgs {base : Addr} {s t : State} {n : Nat} :
    (called base s t n).readReg64 .x0 = (input s).state ∧
    (called base s t n).readReg64 x1 = slot s 6 ∧
    (called base s t n).readReg64 x2 = slot s 8 ∧
    (called base s t n).readReg64 .lr = resume base := ⟨rfl, rfl, rfl, rfl⟩

theorem nestedEntry {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (inside : n < (input s).peers) :
    PeerTopicAt.ARM64.Entry (leaf base) (called base s t n) := by
  let c := called base s t n
  obtain ⟨stateArg, indexArg, outArg, link⟩ := callArgs (base := base) (s := s) (t := t) (n := n)
  change c.readReg64 .x0 = (input s).state at stateArg
  change c.readReg64 x1 = slot s 6 at indexArg
  change c.readReg64 x2 = slot s 8 at outArg
  change c.readReg64 .lr = resume base at link
  have cMemory : c.mem = g s t n := rfl
  have bytesWord : c.mem.read64 (input s).state = s.mem.read64 (input s).state := by
    rw [cMemory]
    simpa [address] using stateWord (offset := 0) e h (by decide)
  have peersWord : c.mem.read64 (address (input s).state 1336) =
      s.mem.read64 (address (input s).state 1336) :=
    stateWord e h (by decide)
  have topicsWord : c.mem.read64 (address (input s).state PeerTopicAt.topicCountField) =
      s.mem.read64 (address (input s).state PeerTopicAt.topicCountField) :=
    stateWord e h (by decide)
  have tableWord : c.mem.read64 (address (input s).state PeerTopicAt.peerTopicOffsetField) =
      s.mem.read64 (address (input s).state PeerTopicAt.peerTopicOffsetField) :=
    stateWord e h (by decide)
  have bytes : PeerTopicAt.ARM64.stateSize c = (input s).bytes := by
    unfold PeerTopicAt.ARM64.stateSize Input.bytes
    rw [stateArg, bytesWord]
    rfl
  have peers : PeerTopicAt.ARM64.peerCount c = (input s).peers := by
    unfold PeerTopicAt.ARM64.peerCount Input.peers
    rw [stateArg]
    change (c.mem.read64 (address (input s).state 1336)).toNat = _
    rw [peersWord]
    rfl
  have topics : (PeerTopicAt.ARM64.topicCount c).toNat = (input s).topics := by
    unfold PeerTopicAt.ARM64.topicCount PeerTopicAt.ARM64.topicCountAddress Input.topics
    rw [stateArg]
    change (c.mem.read64 (address (input s).state PeerTopicAt.topicCountField)).toNat = _
    rw [topicsWord]
    rfl
  have table : (PeerTopicAt.ARM64.tableStart c).toNat = (input s).peerTopicTable := by
    unfold PeerTopicAt.ARM64.tableStart PeerTopicAt.ARM64.tableField Input.peerTopicTable
    rw [stateArg]
    change (c.mem.read64 (address (input s).state PeerTopicAt.peerTopicOffsetField)).toNat = _
    rw [tableWord]
    rfl
  have geometry := e.geometry
  have size : n < 2^64 := by
    have maximum := geometry.peerTopicLayout.peersBound
    unfold PeerTopicAt.maxPeers at maximum
    omega
  have index : (PeerTopicAt.ARM64.peerIndex c).toNat = n := by
    change (c.mem.read64 (c.readReg64 x1)).toNat = n
    rw [indexArg, cMemory, indexWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size]
  have topic : (PeerTopicAt.ARM64.topicIndex c).toNat = (input s).topic := by
    change (c.mem.read64 (c.readReg64 x1 + 8)).toNat = (input s).topic
    rw [indexArg, ← addrShift s 6, cMemory, topicWord]
    simp [Input.topic]
  have away : Disjoint (leaf base) 36 (frame s) 80 := fun a text stack => e.frameLeaf a stack text
  have stateAway : Disjoint (leaf base) 36 (input s).state (input s).bytes :=
    fun a text state => e.stateLeaf a state text
  have leafNow : PeerTopicAt.ARM64.HasImage (leaf base) c.mem := by
    rw [cMemory]
    unfold g
    rw [h.memory]
    exact leafImage ((indicesAgree _ _ away).trans ((localAgree n away).trans
      ((updatesFrame geometry _ h.bounded stateAway).trans (spilledAgree s 6 (by decide) away)))) e.leafImage
  have nat6 := slotNat e.stackExtent (i := 6) (by decide)
  have nat8 := slotNat e.stackExtent (i := 8) (by decide)
  have stateRead (offset width : Nat) (valid : offset + width ≤ (input s).bytes) :
      c.mem.canRead (address (input s).state offset) width = true := by
    rw [cMemory]
    unfold g writtenIndices
    have direct : t.mem.canRead (address (input s).state offset) width = true := by
      rw [h.memory]
      unfold activeMemory
      have baseReadable : (writeWords (spilled s 6) (stateWrites s n)).canRead
          (address (input s).state offset) width = true := by
        have readWords (m : Memory) (ws : List (Addr × Addr)) (granted :
            m.canRead (address (input s).state offset) width = true) :
            (writeWords m ws).canRead (address (input s).state offset) width = true := by
          induction ws generalizing m with
          | nil => exact granted
          | cons w tail ih => exact ih _ (write64_canRead _ _ _ _ _ granted)
        exact readWords _ _ (readWords _ _ (e.stateReadable _ _ valid))
      split
      · exact baseReadable
      · exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ baseReadable))
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ direct)
  have stackRead (i : Fin 9) : c.mem.canRead (slot s i.val) 8 = true := by
    have original := e.stackReadable i
    have keep (m : Memory) (ws : List (Addr × Addr)) (granted : m.canRead (slot s i.val) 8 = true) :
        (writeWords m ws).canRead (slot s i.val) 8 = true := by
      induction ws generalizing m with
      | nil => exact granted
      | cons w tail ih => exact ih _ (write64_canRead _ _ _ _ _ granted)
    have direct := keep _ (stateWrites s n) (keep _ (spill s 6) original)
    have current : t.mem.canRead (slot s i.val) 8 = true := by
      rw [h.memory]
      unfold activeMemory
      split
      · exact direct
      · exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ direct))
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ current)
  change PeerTopicAt.ARM64.Entry (leaf base) c
  refine ⟨leafNow, h.running, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bytes, table, peers, topics]
    exact geometry.peerTopicLayout
  · rw [index, peers]
    exact inside
  · rw [topic, topics]
    exact geometry.topicValid
  · rw [stateArg, bytes]
    exact geometry.stateSpan
  · intro i hi
    rw [stateArg]
    exact stateRead i 1 (by omega)
  · change (c.readReg64 x1).toNat + 16 ≤ 2^64
    rw [indexArg, nat6]
    have := s.sp.isLt
    omega
  · rw [outArg, nat8]
    have := s.sp.isLt
    omega
  · rw [PeerTopicAt.ARM64.tableField, stateArg]
    exact stateRead _ _ (Nat.le_trans (by decide : 1360+8 ≤ 2008) (stateHeaderFits geometry))
  · rw [PeerTopicAt.ARM64.topicCountAddress, stateArg]
    exact stateRead _ _ (Nat.le_trans (by decide : 1352+8 ≤ 2008) (stateHeaderFits geometry))
  · change c.mem.canRead (c.readReg64 x1 + 8) 8 = true
    rw [indexArg, ← addrShift s 6]
    exact stackRead 7
  · change c.mem.canRead (c.readReg64 x1) 8 = true
    rw [indexArg]
    exact stackRead 6
  · rw [outArg, cMemory]
    unfold g writtenIndices
    simp only [Memory.write64, Memory.canWrite, VarintLength.ARM64.write8_allPerm]
    change t.mem.canWrite (slot s 8) 8 = true
    rw [h.memory, activeCanWrite]
    exact e.stackWritable 8
  · change (c.readReg64 .x0).toNat % 8 = 0 ∧ (c.readReg64 x1).toNat % 8 = 0 ∧ (c.readReg64 x2).toNat % 8 = 0
    rw [stateArg, indexArg, outArg, nat6, nat8]
    refine ⟨geometry.stateAligned, ?_, ?_⟩ <;> have := e.stackAligned <;> omega
  · intro a word
    rw [outArg] at word
    have stack : Span (frame s) 80 a := slotInside (by decide : 8 < 9) (by
      obtain ⟨k,kEq⟩ := word
      exact ⟨k, k.isLt, kEq⟩)
    rintro (inState | inIndex)
    · exact e.frameState a stack (by simpa [PeerTopicAt.ARM64.InState, Span, bytes, stateArg] using inState)
    · change PeerTopicAt.ARM64.InInput a (c.readReg64 x1) at inIndex
      rw [indexArg] at inIndex
      rcases inIndex with part | part
      · obtain ⟨k,kEq⟩ := part
        exact slotApart (s := s) (by decide : 6 < 8) (by decide) a
          ⟨k,k.isLt,kEq⟩ (by obtain ⟨j,jEq⟩ := word; exact ⟨j,j.isLt,jEq⟩)
      · rw [← addrShift s 6] at part
        obtain ⟨k,kEq⟩ := part
        exact slotApart (s := s) (by decide : 7 < 8) (by decide) a
          ⟨k,k.isLt,kEq⟩ (by obtain ⟨j,jEq⟩ := word; exact ⟨j,j.isLt,jEq⟩)
  · intro i j overlap
    rw [outArg] at overlap
    exact e.frameLeaf _ (slotInside (by decide : 8 < 9) ⟨i, i.isLt, rfl⟩) ⟨j, j.isLt, overlap⟩
  · intro i equal
    rw [link] at equal
    exact e.wrapperLeaf (resume base) ⟨64, by decide, rfl⟩ ⟨4*i.val, by omega, equal⟩
  · change t.sp.toNat % 16 = 0
    rw [h.stack, frameNat s e.stackExtent]
    have := e.stackAligned
    omega


structure Returned (base : Addr) (s t final : State) (n : Nat) : Prop where
  pc : final.pc = site base 16
  running : final.status = .Running
  sp : final.sp = frame s
  state : final.readReg64 x19 = (input s).state
  topicAddress : final.readReg64 x20 = address (input s).state (input s).topicOffset
  peerIndex : final.readReg64 x21 = BitVec.ofNat 64 n
  topicIndex : final.readReg64 x22 = BitVec.ofNat 64 (input s).topic
  memory : final.mem = (g s t n).write64 (slot s 8) (BitVec.ofNat 64 ((input s).flagsOffset n))
  fp : final.readReg64 .x29 = frame s
  registers : ∀ r : BitVec 5, r ∉ [0, 1, 2, 3, 4, 9, 19, 20, 21, 22, 29, 30] →
    final.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  ambient : loopAmbient final = loopAmbient s
  trace : final.trace = s.trace

theorem returnedLeaf {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (inside : n < (input s).peers) :
    ∃ final, Retires base (nestedTrace base s) (called base s t n) final ∧
      Returned base s t final n := by
  let c := called base s t n
  obtain ⟨final, run, pc, sp, status, trace, memory, ambient, registers⟩ :=
    callLeaf (nestedEntry e h inside)
  obtain ⟨stateArg, indexArg, outArg, link⟩ := callArgs (base := base) (s := s) (t := t) (n := n)
  change (called base s t n).readReg64 Reg.x1 = slot s 6 at indexArg
  change (called base s t n).readReg64 Reg.x2 = slot s 8 at outArg
  have offset : PeerTopicAt.ARM64.resultOffset c = BitVec.ofNat 64 ((input s).flagsOffset n) := by
    have size : n < 2^64 := by
      have maximum := e.geometry.peerTopicLayout.peersBound
      unfold PeerTopicAt.maxPeers at maximum
      omega
    unfold c PeerTopicAt.ARM64.resultOffset PeerTopicAt.ARM64.tableStart PeerTopicAt.ARM64.tableField
      PeerTopicAt.ARM64.topicCount PeerTopicAt.ARM64.topicCountAddress PeerTopicAt.ARM64.peerIndex
      PeerTopicAt.ARM64.topicIndex Input.flagsOffset
    rw [stateArg, indexArg, ← addrShift s 6]
    change BitVec.ofNat 64 (PeerTopicAt.slotOffset
      ((g s t n).read64 (address (input s).state PeerTopicAt.peerTopicOffsetField)).toNat
      ((g s t n).read64 (address (input s).state PeerTopicAt.topicCountField)).toNat
      ((g s t n).read64 (slot s 6)).toNat ((g s t n).read64 (slot s 7)).toNat) = _
    rw [stateWord e h (by decide : PeerTopicAt.peerTopicOffsetField + 8 ≤ 2008),
      stateWord e h (by decide : PeerTopicAt.topicCountField + 8 ≤ 2008), indexWord, topicWord]
    simp [Input.topic, Input.topics, Input.peerTopicTable, input, Nat.mod_eq_of_lt size]
  have exactRun : Retires base (nestedTrace base s) c final := by
    change Retires base ((PeerTopicAt.ARM64.callTrace (leaf base) c).map (leafAccess (leaf base))) c final at run
    unfold nestedTrace
    simp only [PeerTopicAt.ARM64.callTrace, List.map_map, stateArg, indexArg, outArg] at run
    exact run
  have data : final.mem = (g s t n).write64 (slot s 8) (BitVec.ofNat 64 ((input s).flagsOffset n)) := by
    change final.mem = PeerTopicAt.ARM64.referenceMemory c at memory
    unfold PeerTopicAt.ARM64.referenceMemory at memory
    change final.mem = c.mem.write64 (c.readReg64 Reg.x2) (PeerTopicAt.ARM64.resultOffset c) at memory
    rw [offset, outArg] at memory
    exact memory
  refine ⟨final, exactRun, ?_⟩
  refine ⟨pc.trans link, status.trans h.running, sp.trans h.stack, ?_, ?_, ?_, ?_, data, ?_, ?_, ?_, trace.trans h.trace⟩
  · rw [registers 19 (by decide)]
    exact h.state
  · rw [registers 20 (by decide)]
    exact h.topicAddress
  · rw [registers 21 (by decide)]
    exact h.peerIndex
  · rw [registers 22 (by decide)]
    exact h.topicIndex
  · exact (registers 29 (by decide)).trans h.fp
  · intro r safe
    have keep : r ∉ [0#5, 1#5, 3#5, 4#5] := by
      intro excluded
      apply safe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at excluded ⊢
      rcases excluded with eq | eq | eq | eq <;> simp [eq]
    rw [registers r keep]
    have pass (i : BitVec 5) (belongs : i ∈ ([0, 1, 2, 9, 30] : List (BitVec 5))) : r ≠ i := by
      intro collision
      apply safe
      subst i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs ⊢
      rcases belongs with x | x | x | x | x <;> simp [x]
    have r0 := pass 0 (by decide)
    have r1 := pass 1 (by decide)
    have r2 := pass 2 (by decide)
    have r9 := pass 9 (by decide)
    have r30 := pass 30 (by decide)
    change r ≠ 0#5 at r0
    change r ≠ 1#5 at r1
    change r ≠ 2#5 at r2
    change r ≠ 9#5 at r9
    change r ≠ 30#5 at r30
    simpa [called, prepared4, prepared3, prepared2, prepared1, callStart, compared, countLoaded,
      State.readReg64, State.readReg, State.setPC, State.setMem, State.writeReg64, State.writeReg,
      RegFile.read, RegFile.write, r0, r1, r2, r9, r30] using h.registers r safe
  · have lifted := congrArg (fun q : State => {q with sp := 0}) ambient
    exact lifted.trans h.ambient

end Libp2p.FanoutClearTopic.ARM64
