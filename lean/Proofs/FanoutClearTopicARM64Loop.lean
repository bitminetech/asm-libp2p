import Proofs.FanoutClearTopicARM64Prefix

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def activeMemory (s : State) (n : Nat) : Memory :=
  let writes := writeWords (spilled s 6) (stateWrites s n)
  if n = 0 then writes else
    let peer := n - 1
    ((writes.write64 (slot s 6) (BitVec.ofNat 64 peer)).write64
      (slot s 7) (BitVec.ofNat 64 (input s).topic)).write64
        (slot s 8) (BitVec.ofNat 64 ((input s).flagsOffset peer))

def loopAmbient (s : State) : State := { VarintLength.ARM64.ambient s with sp := 0 }

structure Header (base : Addr) (s t : State) (n : Nat) : Prop where
  bounded : n ≤ (input s).peers
  pc : t.pc = site base 8
  running : t.status = .Running
  stack : t.sp = frame s
  state : t.readReg64 x19 = (input s).state
  topicAddress : t.readReg64 x20 = address (input s).state (input s).topicOffset
  peerIndex : t.readReg64 x21 = BitVec.ofNat 64 n
  topicIndex : t.readReg64 x22 = BitVec.ofNat 64 (input s).topic
  memory : t.mem = activeMemory s n
  fp : t.readReg64 .x29 = frame s
  registers : ∀ r : BitVec 5, r ∉ [0, 1, 2, 3, 4, 9, 19, 20, 21, 22, 29, 30] →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  ambient : loopAmbient t = loopAmbient s
  trace : t.trace = s.trace

theorem startHeader {base : Addr} {s : State} (e : Entry base s) :
    Header base s (scanStart base s) 0 := by
  refine ⟨Nat.zero_le _, rfl, e.running, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · simp only [Input.topic, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · intro r away
    have r19 : r ≠ 19#5 := fun eq => away (by simp [eq])
    have r20 : r ≠ 20#5 := fun eq => away (by simp [eq])
    have r21 : r ≠ 21#5 := fun eq => away (by simp [eq])
    have r22 : r ≠ 22#5 := fun eq => away (by simp [eq])
    have r29 : r ≠ 29#5 := fun eq => away (by simp [eq])
    simp [scanStart, topicSet, queryLoaded, stateSet, savePair2, savePair1, fpSet, entered, input,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPC, State.setMem,
      RegFile.read, RegFile.write, r19, r20, r21, r22, r29]

theorem localCallWritesAway {s : State} (m : Memory) (n : Nat) {p : Addr} {extent : Nat}
    (apart : Disjoint p extent (frame s) 80) :
    Agree
      (((m.write64 (slot s 6) (BitVec.ofNat 64 n)).write64 (slot s 7)
        (BitVec.ofNat 64 (input s).topic)).write64 (slot s 8)
          (BitVec.ofNat 64 ((input s).flagsOffset n))) m p extent := by
  have outside (i : Nat) (valid : i < 9) : Disjoint p extent (slot s i) 8 := by
    intro a kept written
    exact apart a kept (subspan (show 8*i + 8 ≤ 80 by omega) written)
  exact (((show Agree m m p extent from fun _ _ => rfl).write64
    (outside 6 (by decide))).write64 (outside 7 (by decide))).write64 (outside 8 (by decide))

theorem localAgree {s : State} {p : Addr} {extent : Nat} (n : Nat)
    (apart : Disjoint p extent (frame s) 80) :
    Agree (activeMemory s n) (writeWords (spilled s 6) (stateWrites s n)) p extent := by
  unfold activeMemory
  split
  · exact fun _ _ => rfl
  · exact localCallWritesAway _ _ apart

theorem loopImage {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) : HasImage base t.mem := by
  rw [h.memory]
  have stack : Disjoint base 132 (frame s) 80 := fun a text stk => e.frameCode a stk text
  have state : Disjoint base 132 (input s).state (input s).bytes :=
    fun a text node => e.stateCode a node text
  exact wrapperImage ((localAgree n stack).trans (updatesFrame e.geometry _ h.bounded state)) (prefixCode e (by decide : 6 ≤ 9))

theorem loopWord {base : Addr} {s t : State} {n offset : Nat} (e : Entry base s)
    (h : Header base s t n) (fits : offset + 8 ≤ 2008) :
    t.mem.read64 (address (input s).state offset) = s.mem.read64 (address (input s).state offset) := by
  rw [h.memory]
  have apart : Disjoint (input s).state (input s).bytes (frame s) 80 :=
    fun a st stk => e.frameState a stk st
  have stack := (spilledAgree s 6 (by decide) apart).subspan
    (Nat.le_trans fits (stateHeaderFits e.geometry))
  have localMem := (localAgree n apart).subspan (Nat.le_trans fits (stateHeaderFits e.geometry))
  have updates := (updatesHeader e.geometry (spilled s 6) h.bounded).subspan fits
  exact ((localMem.trans updates).trans stack).read64


def peerCountValue (s : State) : Addr := s.mem.read64 (address (input s).state peerCountField)
def countLoaded (base : Addr) (s t : State) : State :=
  (t.writeReg64 x9 (peerCountValue s)).setPC (site base 9)
def compared (base : Addr) (s t : State) (n : Nat) : State :=
  { countLoaded base s t with
    pc := site base 10
    pstate := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~(peerCountValue s)) true).2 }

theorem loopReadable {base : Addr} {s t : State} {n offset width : Nat} (e : Entry base s)
    (h : Header base s t n) (fits : offset + width ≤ 2008) :
    t.mem.canRead (address (input s).state offset) width = true := by
  rw [h.memory]
  have apart : Disjoint (input s).state (input s).bytes (frame s) 80 :=
    fun a st stk => e.frameState a stk st
  have stateFit := Nat.le_trans fits (stateHeaderFits e.geometry)
  have stack := (spilledAgree s 6 (by decide) apart).subspan stateFit
  have localMem := (localAgree n apart).subspan stateFit
  have updates := (updatesHeader e.geometry (spilled s 6) h.bounded).subspan fits
  exact ((localMem.trans updates).trans stack).canRead.trans (e.stateReadable offset width stateFit)

theorem loadPeerCount {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    Step base t (countLoaded base s t) (access base s n 8) := by
  have can := loopReadable (offset := peerCountField) (width := 8) e h (by decide)
  have word := loopWord (offset := peerCountField) e h (by decide)
  have obs : observed t instructions[8]! = access base s n 8 := by
    change (t.pc, [((evalAddrMode t (.Offset x19 1336)).1, 8, false)]) = _
    simp [access, h.pc, evalAddrMode, h.state, address, peerCountField]
  have grant : granted t instructions[8]! := by
    constructor
    · intro p len write seen
      change (p,len,write) ∈ (observed t instructions[8]!).2 at seen
      rw [obs] at seen
      simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
      obtain ⟨rfl,rfl,rfl⟩ := seen
      exact can
    · change x19 = .sp → _
      intro impossible
      contradiction
  have run := wrapperStep 8 (loopImage e h) h.running h.pc grant
  change Step base t ((program base).evalInst instructions[8]! t) (observed t instructions[8]!) at run
  rw [obs] at run
  have effect : (program base).evalInst instructions[8]! t = countLoaded base s t := by
    change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset x19 1336)) t = _
    have can' : t.mem.canRead (t.readReg64 x19 + 1336#64) 8 = true := by
      rw [h.state]
      exact can
    have word' : t.mem.read64 (t.readReg64 x19 + 1336#64) = peerCountValue s := by
      rw [h.state]
      exact word
    have stepPC : t.pc + 4 = site base 9 := by
      rw [h.pc]
      simp [site, address, BitVec.add_assoc]
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, can', word', Memory.readSized, State.writeReg, countLoaded,
      State.advancePC, State.setPC]
    exact stepPC
  rwa [effect] at run

theorem comparePeerCount {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    Step base (countLoaded base s t) (compared base s t n) (access base s n 9) := by
  have loaded : HasImage base (countLoaded base s t).mem := by
    change HasImage base t.mem
    exact loopImage e h
  have live : (countLoaded base s t).status = .Running := h.running
  have run := wrapperStep (s := countLoaded base s t) 9 loaded live rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base (countLoaded base s t) ((program base).evalInst instructions[9]! (countLoaded base s t))
    (observed (countLoaded base s t) instructions[9]!) at run
  have effect : (program base).evalInst instructions[9]! (countLoaded base s t) = compared base s t n := by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr x21 x9 .LSL 0) (countLoaded base s t) = _
    have peer := h.peerIndex
    simp [State.readReg64, State.readReg, RegFile.read] at peer
    simp [Program.evalInst, execInstWithSvc, countLoaded, compared, State.advancePC, State.setPC,
      State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.setPState, RegFile.read, RegFile.write,
      evalAddSub, peer, shiftVal, shift64, site, address, BitVec.add_assoc]
  rw [effect] at run
  exact run


private theorem carryUnsigned (x y : Addr) :
    (AddWithCarry64 x (~~~y) true).2.c = BitVec.ule y x := by
  change (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb = BitVec.ule y x
  have xl := x.isLt
  have yl := y.isLt
  have small : 2^64 - 1 - y.toNat + x.toNat < 2^65 := by omega
  have total : 1 + (2^64 - 1 - y.toNat + x.toNat) < 2^65 := by omega
  have xn : x.toNat < 2^65 := by omega
  have yn : 2^64 - 1 - y.toNat < 2^65 := by omega
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_not, Nat.mod_eq_of_lt xn, Nat.mod_eq_of_lt yn, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt total]
  change decide (2^64 ≤ (1 + (2^64 - 1 - y.toNat + x.toNat)) % 2^65) = decide (y.toNat ≤ x.toNat)
  simp only [Nat.mod_eq_of_lt total]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h, show 2^64 ≤ 1 + (2^64 - 1 - y.toNat + x.toNat) by omega]
  · simp [h, show ¬ 2^64 ≤ 1 + (2^64 - 1 - y.toNat + x.toNat) by omega]

theorem branchAtHeader {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    Step base (compared base s t n)
      ((compared base s t n).setPC (site base (if n < (input s).peers then 11 else 28)))
      (access base s n 10) := by
  have load : HasImage base (compared base s t n).mem := by
    change HasImage base t.mem
    exact loopImage e h
  have live : (compared base s t n).status = .Running := h.running
  have run := wrapperStep (s := compared base s t n) 10 load live rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base (compared base s t n) ((program base).evalInst instructions[10]! (compared base s t n))
    (observed (compared base s t n) instructions[10]!) at run
  have effect : (program base).evalInst instructions[10]! (compared base s t n) =
      (compared base s t n).setPC (site base (if n < (input s).peers then 11 else 28)) := by
    change (program base).evalInst (.bCond .CS 72) (compared base s t n) = _
    have max := e.geometry.peerTopicLayout.peersBound
    have size : n < 2^64 := by
      unfold PeerTopicAt.maxPeers at max
      have := h.bounded
      omega
    have count : (peerCountValue s).toNat = (input s).peers := rfl
    have cmp : BitVec.ule (peerCountValue s) (BitVec.ofNat 64 n) =
        decide ((input s).peers ≤ n) := by
      simp [BitVec.ule, count, Nat.mod_eq_of_lt size]
    by_cases next : n < (input s).peers
    · have carry : BitVec.ule (peerCountValue s) (BitVec.ofNat 64 n) = false := by
        rw [cmp, decide_eq_false (by omega)]
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, compared, State.advancePC, State.setPC,
        carryUnsigned, carry, next, site, address, BitVec.add_assoc]
    · have carry : BitVec.ule (peerCountValue s) (BitVec.ofNat 64 n) = true := by
        rw [cmp, decide_eq_true (by omega)]
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, compared, State.setPC,
        carryUnsigned, carry, next, site, address, BitVec.add_assoc]
  rw [effect] at run
  exact run

end Libp2p.FanoutClearTopic.ARM64
