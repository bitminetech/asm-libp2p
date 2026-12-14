import Proofs.GossipInReadyX86_64Prefix

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option maxHeartbeats 1000000

theorem slot_nat {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) (i : Fin 7) :
    (slot s i.val).toNat = s.regs.rsp.toNat - 48 + 8 * i.val := by
  have sp := e.stackExtent.1
  have extent := e.stackExtent.2
  have hi := i.isLt
  have v : (48#64 : Addr).toNat ≤ s.regs.rsp.toNat := sp
  have word := BitVec.toNat_sub_of_le v
  change (s.regs.rsp - 48#64 + BitVec.ofNat 64 (8 * i.val)).toNat = _
  rw [BitVec.toNat_add, word]
  change (s.regs.rsp.toNat - 48 + (BitVec.ofNat 64 (8 * i.val)).toNat) % 2^64 = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i.val < 2^64)]
  exact Nat.mod_eq_of_lt (by change s.regs.rsp.toNat - 48 + 8 * i.val < 2^64; omega)

theorem slot_align {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) (i : Fin 7) :
    (slot s i.val).toNat % 8 = 0 := by
  rw [slot_nat e i]
  have := e.stackAligned
  have := e.stackExtent.1
  omega

theorem slot_extent {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) (i : Fin 7) :
    (slot s i.val).toNat + 8 ≤ 2^64 := by
  rw [slot_nat e i]
  have := e.stackExtent.1
  have := e.stackExtent.2
  have := i.isLt
  omega

theorem slot_disjoint {s : Cpu} (i j : Fin 7) (different : i ≠ j) :
    Disjoint (slot s i.val) 8 (slot s j.val) 8 := by
  rintro a ⟨u, within, here⟩ ⟨v, bound, there⟩
  have same := here.symm.trans there
  unfold slot at same
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s)).mp same)
  have hi := i.isLt
  have hj := j.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i.val + u < 2^64),
    Nat.mod_eq_of_lt (by omega : 8 * j.val + v < 2^64)] at eq
  exact different (Fin.eq_of_val_eq (by omega))

theorem read_subspan {m n : Mem} {p : Addr} {extent off : Nat}
    (agreement : Agree m n p extent) (fits : off + 8 ≤ extent) :
    m.readSize .q (address p off) = n.readSize .q (address p off) :=
  (show Agree m n (address p off) 8 from fun a h => agreement a (subspan fits h)).readWord


theorem headerBound {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) :
    2008 ≤ (input s).bytes := by
  have start := e.layout.streams.offsetAfterHeader
  have fits := e.layout.streams.tableFits
  change 2008 ≤ (input s).streamTable.toNat at start
  omega

abbrev Area := Fin 7

abbrev WordWrites := List (Area × Addr)

def frameWrites (base : Addr) (s : Cpu) : WordWrites :=
  [(1, stateAddr s), (2, queryAddr s), (0, streamResume base), (3, (input s).streamIndex),
   (4, (input s).peerIndex), (0, peerResume base), (5, BitVec.ofNat 64 (input s).peerOffset)]

def save (s : Cpu) (m : Mem) (w : Area × Addr) : Mem := m.writeSize .q (slot s w.1.val) w.2

def stageMemory (base : Addr) (s : Cpu) (i : Nat) : Mem :=
  ((frameWrites base s).take i).foldl (save s) s.mem

theorem frame_agree (base : Addr) (s : Cpu) (i : Nat) {a : Addr} {n : Nat}
    (apart : Disjoint a n (frame s) 56) : Agree (stageMemory base s i) s.mem a n := by
  unfold stageMemory
  generalize (frameWrites base s).take i = writes
  suffices ∀ m, Agree (writes.foldl (save s) m) m a n from this _
  induction writes with
  | nil => exact fun _ _ _ => rfl
  | cons word rest ih =>
    intro m p mem
    exact (ih (save s m word) p mem).trans
      (((show Agree m m a n from fun _ _ => rfl).writeWord
        (fun x h w => apart x h (slot_frame s _ (by have := word.1.isLt; omega) w))) p mem)


theorem frame_read (base : Addr) (s : Cpu) (i : Nat) (before after : WordWrites) (j : Area) (value : Addr)
    (written : (frameWrites base s).take i = before ++ (j, value) :: after)
    (last : ∀ w ∈ after, w.1 ≠ j) : (stageMemory base s i).readSize .q (slot s j.val) = value := by
  rw [stageMemory, written, List.foldl_append, List.foldl_cons]
  have preserve (m : Mem) :
      (after.foldl (save s) m).readSize .q (slot s j.val) = m.readSize .q (slot s j.val) := by
    clear written
    induction after generalizing m with
    | nil => rfl
    | cons w rest ih =>
      rw [List.foldl_cons, ih (fun v h => last v (List.mem_cons_of_mem _ h))]
      exact readWord_disjoint _ _ _ _ (slot_disjoint j w.1 (Ne.symm (last w List.mem_cons_self)))
  rw [preserve]
  exact readSize_writeSize_q _ _ _


structure StreamReady (base : Addr) (s t : Cpu) : Prop where
  pc : t.rip = streamEntry base
  running : t.ms = none
  sp : t.regs.rsp = slot s 0
  state : t.regs.rdi = stateAddr s
  query : t.regs.rsi = queryAddr s
  output : t.regs.rdx = slot s 3
  memory : t.mem = streamSetupMemory base s

private theorem streamReturn_apart (base : Addr) :
    ∀ off ∈ StreamIndex.X86_64.offsets, streamResume base ≠ streamEntry base + BitVec.ofNat 64 off := by
  intro off h hit
  have bound : ∀ off ∈ StreamIndex.X86_64.offsets, off < 24208 := by decide +kernel
  have fits := bound off h
  change base + 23#64 = base - 24208#64 + BitVec.ofNat 64 off at hit
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at hit
  have moved := congrArg (fun v => 24208#64 + v) ((BitVec.add_right_inj base).mp hit)
  change 24231#64 = 24208#64 + (-24208#64 + BitVec.ofNat 64 off) at moved
  rw [← BitVec.add_assoc, show 24208#64 + (-24208#64) = 0#64 by rfl, BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  change 24231 = off % 2^64 at n
  rw [Nat.mod_eq_of_lt (by omega : off < 2^64)] at n
  omega

private theorem streamFacts {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (r : StreamReady base s t) :
    StreamIndex.X86_64.stateSize t = (input s).bytes ∧
    StreamIndex.X86_64.tableStart t = (input s).streamTable ∧
    StreamIndex.X86_64.tableCount t = (input s).streamCount ∧
    StreamIndex.X86_64.inputOffset t = (input s).streamOffset := by
  have mem : t.mem = stageMemory base s 3 := r.memory
  have h := headerBound e
  have amount (n : Nat) (fits : n + 8 ≤ 2008) : n + 8 ≤ (input s).bytes := Nat.le_trans fits h
  have stateMem := frame_agree base s 3 e.stateFrame
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold StreamIndex.X86_64.stateSize
    rw [r.state, mem]
    have value := read_subspan stateMem (amount 0 (by decide))
    change (stageMemory base s 3).readSize .q (stateAddr s + 0#64) =
      s.mem.readSize .q (stateAddr s + 0#64) at value
    rw [BitVec.add_zero] at value
    exact congrArg BitVec.toNat value
  · unfold StreamIndex.X86_64.tableStart StreamIndex.X86_64.tableField
    rw [r.state, mem]
    exact read_subspan stateMem (amount StreamIndex.streamOffsetField (by decide))
  · unfold StreamIndex.X86_64.tableCount StreamIndex.X86_64.tableField
    rw [r.state, mem, BitVec.add_assoc]
    exact congrArg BitVec.toNat (read_subspan stateMem (amount 1320 (by decide)))
  · unfold StreamIndex.X86_64.inputOffset
    rw [r.query, mem]
    exact (frame_agree base s 3 e.queryFrame).readWord

theorem streamBoundary {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (r : StreamReady base s t) : StreamIndex.X86_64.Entry (streamEntry base) t := by
  have hdr := headerBound e
  have mem : t.mem = stageMemory base s 3 := r.memory
  obtain ⟨size, start, count, index⟩ := streamFacts e r
  have resume : t.mem.readSize .q t.regs.rsp = streamResume base := by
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
  · rw [mem]
    have same := frame_agree base s 3 (fun a text stack => e.frameStream a stack text)
    unfold StreamIndex.X86_64.ImageLoaded StreamIndex.X86_64.memoryImage at *
    refine Eq.trans ?_ e.streamImage
    apply List.map_congr_left
    intro i inside
    rw [same _ ⟨i, List.mem_range.mp inside, rfl⟩]
  · exact r.running
  · exact r.pc
  · rw [size, start, count]
    exact e.layout.streams
  · rw [start, index, count]
    exact e.layout.stream
  · rw [size, r.state]
    exact e.layout.stateSpan
  · rw [size, r.state]
    exact e.stateCanonical
  · rw [r.query]
    exact e.layout.querySpan
  · rw [r.output]
    exact slot_extent e 3
  · rw [r.state, r.query, r.output]
    exact ⟨e.layout.stateAligned, e.layout.queryAligned, slot_align e 3⟩
  · unfold StreamIndex.X86_64.tableField
    rw [r.state]
    intro i
    have bound := i.isLt
    have fits : StreamIndex.streamOffsetField + i.val < (input s).bytes := by
      unfold StreamIndex.streamOffsetField
      omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.stateCanonical _ fits
  · rw [r.query]
    exact e.queryCanonical
  · rw [r.output]
    intro i
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.stackCanonical ⟨24 + i.val, by have := i.isLt; omega⟩
  · rw [r.sp]
    intro i
    change canonical (frame s + 0#64 + BitVec.ofNat 64 i.val) = true
    rw [BitVec.add_zero]
    exact e.stackCanonical ⟨i.val, by have := i.isLt; omega⟩
  · exact aligned
  · unfold StreamIndex.X86_64.InState
    rw [r.state, r.query, r.output, size]
    intro a ⟨i, value⟩ member
    have frameByte := slot_frame s 3 (by decide) ⟨i.val,i.isLt,value⟩
    rcases member with ⟨j, bound, state⟩ | ⟨j, query⟩
    · exact e.stateFrame a ⟨j,bound,state⟩ frameByte
    · exact e.queryFrame a ⟨j.val,j.isLt,query⟩ frameByte
  · rw [r.output, r.sp]
    intro i j h
    exact slot_disjoint 3 0 (by decide) _
      ⟨i.val,i.isLt,rfl⟩ ⟨j.val,j.isLt,h⟩
  · rw [r.output]
    intro i j h
    exact e.frameStream _ (slot_frame s 3 (by decide) ⟨i.val,i.isLt,rfl⟩) ⟨j.val,j.isLt,h⟩
  · rw [resume]
    exact e.resumeCanonical.1
  · rw [resume]
    exact streamReturn_apart base

theorem returnsStream {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (r : StreamReady base s t) :
    ∃ u, Retires rights base (streamTrace base s) t u ∧
      u.rip = streamResume base ∧ u.ms = none ∧ u.regs.rsp = localStack s ∧
      u.mem = streamMemory base s ∧ ambient u = ambient t ∧
      (∀ reg : GPR, reg ∉ ([.rax, .rcx, .rsp] : List GPR) → u.regs.get reg = t.regs.get reg) := by
  have trace : StreamIndex.X86_64.callTrace (streamEntry base) t = streamTrace base s := by
    unfold StreamIndex.X86_64.callTrace StreamIndex.X86_64.tableField
    rw [r.state, r.query, r.output, r.sp]
    rfl
  have grants : ∀ ev ∈ StreamIndex.X86_64.callTrace (streamEntry base) t, grant rights ev := by
    rw [trace]
    intro ev member w a n seen
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    unfold StreamIndex.X86_64.eventAt at seen
    dsimp only at seen
    split at seen
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      simpa [address] using e.queryReadable 0 8 (by decide)
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.stateReadable 1312 8 (Nat.le_trans (by decide : 1312 + 8 ≤ 2008) (headerBound e))
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.stackWritable 3
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.stackReadable 0
    · exact (List.not_mem_nil seen).elim
  have code (j : Fin StreamIndex.X86_64.image.length) :
      rights.execute (streamEntry base + BitVec.ofNat 64 j.val) 1 :=
    e.executable _ (.inr (.inl ⟨j.val,j.isLt,rfl⟩))
  obtain ⟨u, retired, live, rip, sp, mem, air, regs⟩ := callStream (streamBoundary e r) grants code
  rw [trace] at retired
  refine ⟨u,retired,?_,live,?_,?_,air,regs⟩
  · rw [rip,r.memory,r.sp]
    exact readSize_writeSize_q _ _ _
  · rw [sp,r.sp,← nested_slot]
    exact BitVec.sub_add_cancel (localStack s) 8#64
  · obtain ⟨_, table, _, index⟩ := streamFacts e r
    rw [mem,StreamIndex.X86_64.referenceMemory,r.output,r.memory,StreamIndex.X86_64.resultIndex,table,index]
    rfl

structure PeerReady (base : Addr) (s t : Cpu) : Prop where
  pc : t.rip = peerEntry base
  running : t.ms = none
  sp : t.regs.rsp = slot s 0
  state : t.regs.rdi = stateAddr s
  query : t.regs.rsi = slot s 4
  output : t.regs.rdx = slot s 5
  memory : t.mem = peerSetupMemory base s

private theorem peerReturn_apart (base : Addr) :
    ∀ off ∈ PeerAt.X86_64.offsets, peerResume base ≠ peerEntry base + BitVec.ofNat 64 off := by
  intro off h hit
  have bound : ∀ off ∈ PeerAt.X86_64.offsets, off < 9776 := by decide +kernel
  have fits := bound off h
  change base + 60#64 = base - 9776#64 + BitVec.ofNat 64 off at hit
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at hit
  have moved := congrArg (fun v => 9776#64 + v) ((BitVec.add_right_inj base).mp hit)
  change 9836#64 = 9776#64 + (-9776#64 + BitVec.ofNat 64 off) at moved
  rw [← BitVec.add_assoc, show 9776#64 + (-9776#64) = 0#64 by rfl, BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  change 9836 = off % 2^64 at n
  rw [Nat.mod_eq_of_lt (by omega : off < 2^64)] at n
  omega

private theorem peerFacts {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (r : PeerReady base s t) :
    PeerAt.X86_64.stateSize t = (input s).bytes ∧
    PeerAt.X86_64.tableStart t = (input s).peerTable ∧
    PeerAt.X86_64.tableCount t = (input s).peerCount ∧
    PeerAt.X86_64.indexValue t = (input s).peerIndex := by
  have mem : t.mem = stageMemory base s 6 := r.memory
  have h := headerBound e
  have amount (n : Nat) (fits : n + 8 ≤ 2008) : n + 8 ≤ (input s).bytes := Nat.le_trans fits h
  have stateMem := frame_agree base s 6 e.stateFrame
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PeerAt.X86_64.stateSize
    rw [r.state, mem]
    have value := read_subspan stateMem (amount 0 (by decide))
    change (stageMemory base s 6).readSize .q (stateAddr s + 0#64) =
      s.mem.readSize .q (stateAddr s + 0#64) at value
    rw [BitVec.add_zero] at value
    exact congrArg BitVec.toNat value
  · unfold PeerAt.X86_64.tableStart PeerAt.X86_64.tableField
    rw [r.state, mem]
    exact read_subspan stateMem (amount PeerAt.peerOffsetField (by decide))
  · unfold PeerAt.X86_64.tableCount PeerAt.X86_64.tableField
    rw [r.state, mem, BitVec.add_assoc]
    exact congrArg BitVec.toNat (read_subspan stateMem (amount 1336 (by decide)))
  · unfold PeerAt.X86_64.indexValue
    rw [r.query, mem]
    exact frame_read base s 6 [(1, stateAddr s), (2, queryAddr s), (0, streamResume base),
      (3, (input s).streamIndex)] [(0, peerResume base)] 4 (input s).peerIndex rfl (by simp)


theorem peerBoundary {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (r : PeerReady base s t) : PeerAt.X86_64.Entry (peerEntry base) t := by
  have hdr := headerBound e
  have mem : t.mem = stageMemory base s 6 := r.memory
  obtain ⟨size, start, count, index⟩ := peerFacts e r
  have resume : t.mem.readSize .q t.regs.rsp = peerResume base := by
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
  · rw [mem]
    have same := frame_agree base s 6 (fun a text stack => e.framePeer a stack text)
    unfold PeerAt.X86_64.ImageLoaded PeerAt.X86_64.memoryImage at *
    refine Eq.trans ?_ e.peerImage
    apply List.map_congr_left
    intro i inside
    rw [same _ ⟨i, List.mem_range.mp inside, rfl⟩]
  · exact r.running
  · exact r.pc
  · rw [size, start, count]
    exact e.layout.peers
  · rw [index, count]
    exact e.layout.peer
  · rw [size, r.state]
    exact e.layout.stateSpan
  · rw [size, r.state]
    exact e.stateCanonical
  · rw [r.query]
    exact slot_extent e 4
  · rw [r.output]
    exact slot_extent e 5
  · rw [r.state, r.query, r.output]
    exact ⟨e.layout.stateAligned, slot_align e 4, slot_align e 5⟩
  · unfold PeerAt.X86_64.tableField
    rw [r.state]
    intro i
    have bound := i.isLt
    have fits : PeerAt.peerOffsetField + i.val < (input s).bytes := by
      unfold PeerAt.peerOffsetField
      omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.stateCanonical _ fits
  · rw [r.query]
    intro i
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.stackCanonical ⟨32 + i.val, by have := i.isLt; omega⟩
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
  · unfold PeerAt.X86_64.InState
    rw [r.state, r.query, r.output, size]
    intro a ⟨i, value⟩ member
    have frameByte := slot_frame s 5 (by decide) ⟨i.val,i.isLt,value⟩
    rcases member with ⟨j, bound, state⟩ | ⟨j, query⟩
    · exact e.stateFrame a ⟨j,bound,state⟩ frameByte
    · exact slot_disjoint 5 4 (by decide) a ⟨i.val,i.isLt,value⟩ ⟨j.val,j.isLt,query⟩
  · rw [r.output, r.sp]
    intro i j h
    exact slot_disjoint 5 0 (by decide) _
      ⟨i.val,i.isLt,rfl⟩ ⟨j.val,j.isLt,h⟩
  · rw [r.output]
    intro i j h
    exact e.framePeer _ (slot_frame s 5 (by decide) ⟨i.val,i.isLt,rfl⟩) ⟨j.val,j.isLt,h⟩
  · rw [resume]
    exact e.resumeCanonical.2
  · rw [resume]
    exact peerReturn_apart base

theorem returnsPeer {rights : Rights} {base : Addr} {s t : Cpu} (e : Entry rights base s)
    (r : PeerReady base s t) :
    ∃ u, Retires rights base (peerTrace base s) t u ∧
      u.rip = peerResume base ∧ u.ms = none ∧ u.regs.rsp = localStack s ∧
      u.mem = peerMemory base s ∧ ambient u = ambient t ∧
      (∀ reg : GPR, reg ∉ ([.rax, .rsp] : List GPR) → u.regs.get reg = t.regs.get reg) := by
  have trace : PeerAt.X86_64.callTrace (peerEntry base) t = peerTrace base s := by
    unfold PeerAt.X86_64.callTrace PeerAt.X86_64.tableField
    rw [r.state, r.query, r.output, r.sp]
    rfl
  have grants : ∀ ev ∈ PeerAt.X86_64.callTrace (peerEntry base) t, grant rights ev := by
    rw [trace]
    intro ev member w a n seen
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    unfold PeerAt.X86_64.eventAt at seen
    dsimp only at seen
    split at seen
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.stackReadable 4
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.stateReadable 1328 8 (Nat.le_trans (by decide : 1328 + 8 ≤ 2008) (headerBound e))
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.stackWritable 5
    · simp only [List.mem_singleton,Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩
      exact e.stackReadable 0
    · exact (List.not_mem_nil seen).elim
  have code (j : Fin PeerAt.X86_64.image.length) :
      rights.execute (peerEntry base + BitVec.ofNat 64 j.val) 1 :=
    e.executable _ (.inr (.inr ⟨j.val,j.isLt,rfl⟩))
  obtain ⟨u, retired, live, rip, sp, mem, air, regs⟩ := callPeer (peerBoundary e r) grants code
  rw [trace] at retired
  refine ⟨u,retired,?_,live,?_,?_,air,regs⟩
  · rw [rip,r.memory,r.sp]
    exact readSize_writeSize_q _ _ _
  · rw [sp,r.sp,← nested_slot]
    exact BitVec.sub_add_cancel (localStack s) 8#64
  · obtain ⟨_, table, _, index⟩ := peerFacts e r
    rw [mem,PeerAt.X86_64.referenceMemory,r.output,r.memory,PeerAt.X86_64.resultOffset,table,index]
    rfl

end Libp2p.GossipInReady.X86_64
