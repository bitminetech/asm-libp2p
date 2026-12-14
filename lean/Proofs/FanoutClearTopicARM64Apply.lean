import Proofs.FanoutClearTopicARM64EnterLeaf

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)

theorem returnedStateAgree {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) :
    Agree final.mem (writeWords (spilled s 6) (stateWrites s n)) (input s).state (input s).bytes := by
  have apart : Disjoint (input s).state (input s).bytes (frame s) 80 :=
    fun a state stack => e.frameState a stack state
  rw [r.memory]
  change Agree (((t.mem.write64 (slot s 6) _).write64 (slot s 7) _).write64 (slot s 8) _) _ _ _
  rw [h.memory]
  exact (localCallWritesAway _ n apart).trans (localAgree n apart)

theorem returnedFlags {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    final.mem.read64 ((input s).flagsAddress n) = (input s).flags n := by
  have reads := ((returnedStateAgree e h r).subspan (flagsFits e.geometry valid)).read64
  exact reads.trans (nthRowAtStep e.geometry _ valid
    (spilledAgree s 6 (by decide) (fun a state stack => e.frameState a stack state)))

theorem returnedCount {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) :
    final.mem.read64 (input s).countAddress = BitVec.ofNat 64 ((input s).remaining n) := by
  have reads := ((returnedStateAgree e h r).subspan (countFits e.geometry)).read64
  exact reads.trans (countAtStep e.geometry _
    (spilledAgree s 6 (by decide) (fun a state stack => e.frameState a stack state)) h.bounded)

theorem returnedOffset {base : Addr} {s t final : State} {n : Nat} (r : Returned base s t final n) :
    final.mem.read64 (slot s 8) = BitVec.ofNat 64 ((input s).flagsOffset n) := by
  rw [r.memory]
  exact VarintLength.ARM64.read64_after_write64 _ _ _

theorem returnedImage {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) : HasImage base final.mem := by
  rw [r.memory]
  change HasImage base (((t.mem.write64 (slot s 6) _).write64 (slot s 7) _).write64 (slot s 8) _)
  exact wrapperImage (localCallWritesAway _ n (fun a code stack => e.frameCode a stack code)) (loopImage e h)

set_option maxHeartbeats 1200000 in
theorem returnedReadable {base : Addr} {s t final : State} {n : Nat}
    (h : Header base s t n) (r : Returned base s t final n)
    (a : Addr) (width : Nat) (initial : s.mem.canRead a width = true) :
    final.mem.canRead a width = true := by
  have spills : ∀ (m : Memory) (ws : List (Addr × Addr)), m.canRead a width = true →
      (writeWords m ws).canRead a width = true := by
    intro m ws
    induction ws generalizing m with
    | nil => exact id
    | cons w tail ih =>
      intro ok
      exact ih _ (MplexHeader.ARM64.Memory.write64_canRead _ _ _ _ _ ok)
  have ok : (writeWords (spilled s 6) (stateWrites s n)).canRead a width = true :=
    spills _ _ (spills _ _ initial)
  have keep (m : Memory) (dst v : Addr) (h : m.canRead a width = true) :
      (m.write64 dst v).canRead a width = true :=
    MplexHeader.ARM64.Memory.write64_canRead _ _ _ _ _ h
  have preserves : (activeMemory s n).canRead a width = true := by
    unfold activeMemory
    split
    · exact ok
    · exact keep _ _ _ (keep _ _ _ (keep _ _ _ ok))
  rw [r.memory]
  unfold g writtenIndices
  rw [h.memory]
  exact keep _ _ _ (keep _ _ _ (keep _ _ _ preserves))

def offsetLoaded (base : Addr) (s final : State) (n : Nat) : State :=
  (final.writeReg64 x9 (BitVec.ofNat 64 ((input s).flagsOffset n))).setPC (site base 17)

set_option linter.unusedSimpArgs false in
theorem loadOffset {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) :
    Step base final (offsetLoaded base s final n) (access base s n 16) := by
  have can := returnedReadable h r (slot s 8) 8 (e.stackReadable 8)
  have word := returnedOffset r
  have aligned : final.spAligned = true := frameAligned r.sp e.stackExtent e.stackAligned
  have obs : observed final instructions[16]! = access base s n 16 := by
    change (final.pc, [((evalAddrMode final (.Offset .sp 64)).1, 8, false)]) = _
    simp [access, r.pc, evalAddrMode, State.readReg64, State.readReg, r.sp, slot, address]
  have grant : granted final instructions[16]! := by
    constructor
    · intro p len write seen
      change (p,len,write) ∈ (observed final instructions[16]!).2 at seen
      rw [obs] at seen
      simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
      obtain ⟨rfl,rfl,rfl⟩ := seen
      exact can
    · exact fun _ => aligned
  have run := wrapperStep 16 (returnedImage e h r) r.running r.pc grant
  change Step base final ((program base).evalInst instructions[16]! final) (observed final instructions[16]!) at run
  rw [obs] at run
  have effect : (program base).evalInst instructions[16]! final = offsetLoaded base s final n := by
    change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset .sp 64)) final = _
    have stepPC : final.pc + 4 = site base 17 := by
      rw [r.pc]
      simp [site, address, BitVec.add_assoc]
    have memCan : final.mem.canRead (final.sp + 64#64) 8 = true := by rw [r.sp]; exact can
    have memWord : final.mem.read64 (final.sp + 64#64) = BitVec.ofNat 64 ((input s).flagsOffset n) := by
      rw [r.sp]
      exact word
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, aligned, State.readReg64, State.readReg, memCan, memWord,
      Memory.readSized, State.writeReg, offsetLoaded, State.advancePC, State.setPC]
    exact stepPC
  rwa [effect] at run

def flagsAddressSet (base : Addr) (s final : State) (n : Nat) : State :=
  ((offsetLoaded base s final n).writeReg64 .x0 ((input s).flagsAddress n)).setPC (site base 18)

set_option linter.unusedSimpArgs false in
theorem selectFlags {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) :
    Step base (offsetLoaded base s final n) (flagsAddressSet base s final n) (access base s n 17) := by
  let stage := offsetLoaded base s final n
  have image : HasImage base stage.mem := by
    change HasImage base final.mem
    exact returnedImage e h r
  have run := wrapperStep (s := stage) 17 image r.running rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base stage ((program base).evalInst instructions[17]! stage) (access base s n 17) at run
  have effect : (program base).evalInst instructions[17]! stage = flagsAddressSet base s final n := by
    change (program base).evalInst (.addSubShift .W64 .ADD .x0 x19 x9 .LSL 0) stage = _
    have state : stage.readReg64 x19 = (input s).state := r.state
    have offset : stage.readReg64 x9 = BitVec.ofNat 64 ((input s).flagsOffset n) := rfl
    have pc : stage.pc + 4#64 = site base 18 := by
      change site base 17 + 4#64 = site base 18
      simp [site, address, BitVec.add_assoc]
    change stage.readReg .W64 x19 = _ at state
    change stage.readReg .W64 x9 = _ at offset
    change _ = (stage.writeReg64 .x0 ((input s).flagsAddress n)).setPC (site base 18)
    simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, State.writeReg64,
      shiftVal, shift64, evalAddSub, AddWithCarry64, state, offset, Input.flagsAddress, address, pc,
      State.writeReg, RegFile.write, BitVec.setWidth_add]
    rw [BitVec.add_comm]
  rwa [effect] at run

def flagsLoaded (base : Addr) (s final : State) (n : Nat) : State :=
  ((flagsAddressSet base s final n).writeReg64 x9 ((input s).flags n)).setPC (site base 19)

set_option linter.unusedSimpArgs false in
theorem loadFlags {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    Step base (flagsAddressSet base s final n) (flagsLoaded base s final n) (access base s n 18) := by
  let stage := flagsAddressSet base s final n
  have ptr : stage.readReg64 .x0 = (input s).flagsAddress n := rfl
  have image : HasImage base stage.mem := by change HasImage base final.mem; exact returnedImage e h r
  have can : stage.mem.canRead ((input s).flagsAddress n) 8 = true :=
    returnedReadable h r _ _ (e.stateReadable _ _ (flagsFits e.geometry valid))
  have word : stage.mem.read64 ((input s).flagsAddress n) = (input s).flags n := by
    change final.mem.read64 _ = _
    exact returnedFlags e h r valid
  have pc : stage.pc = site base 18 := rfl
  have obs : observed stage instructions[18]! = access base s n 18 := by
    change (stage.pc, [((evalAddrMode stage (.Offset .x0 0)).1, 8, false)]) = _
    simp [access, pc, evalAddrMode, ptr]
  have grant : granted stage instructions[18]! := by
    constructor
    · intro p len write seen
      change (p,len,write) ∈ (observed stage instructions[18]!).2 at seen
      rw [obs] at seen
      simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
      obtain ⟨rfl,rfl,rfl⟩ := seen
      exact can
    · intro impossible
      contradiction
  have run := wrapperStep 18 image r.running pc grant
  change Step base stage ((program base).evalInst instructions[18]! stage) (observed stage instructions[18]!) at run
  rw [obs] at run
  have effect : (program base).evalInst instructions[18]! stage = flagsLoaded base s final n := by
    change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset .x0 0)) stage = _
    have next : stage.pc + 4#64 = site base 19 := by rw [pc]; simp [site, address, BitVec.add_assoc]
    change _ = (stage.writeReg64 x9 ((input s).flags n)).setPC (site base 19)
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, ptr, can, word, Memory.readSized, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, next]
  rwa [effect] at run

def flagsTested (base : Addr) (s final : State) (n : Nat) : State :=
  let stage := flagsLoaded base s final n
  let masked := (input s).flags n &&& 4#64
  { stage with pc := site base 20, pstate := ⟨masked.msb, masked == 0#64, false, false⟩ }

def flagsSelected (base : Addr) (s final : State) (n : Nat) : State :=
  (flagsTested base s final n).setPC (site base (if member ((input s).flags n) then 21 else 26))

set_option linter.unusedSimpArgs false in
theorem testFlags {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) :
    Step base (flagsLoaded base s final n) (flagsTested base s final n) (access base s n 19) := by
  let stage := flagsLoaded base s final n
  have image : HasImage base stage.mem := by change HasImage base final.mem; exact returnedImage e h r
  have run := wrapperStep (s := stage) 19 image r.running rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base stage ((program base).evalInst instructions[19]! stage) (access base s n 19) at run
  have effect : (program base).evalInst instructions[19]! stage = flagsTested base s final n := by
    change (program base).evalInst (.logicalImm .W64 .ANDS .xzr x9 4) stage = _
    have flags : stage.readReg .W64 x9 = (input s).flags n := rfl
    have pc : stage.pc + 4#64 = site base 20 := by
      change site base 19 + 4#64 = site base 20
      simp [site, address, BitVec.add_assoc]
    change _ = {stage with pc := site base 20, pstate := ⟨_, _, false, false⟩}
    simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.advancePC,
      State.writeReg, State.writeReg64, State.setPState, flags, pc, RegFile.write, State.setPC]
  rwa [effect] at run

set_option linter.unusedSimpArgs false in
theorem chooseFlags {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) :
    Step base (flagsTested base s final n) (flagsSelected base s final n) (access base s n 20) := by
  let stage := flagsTested base s final n
  have image : HasImage base stage.mem := by change HasImage base final.mem; exact returnedImage e h r
  have run := wrapperStep (s := stage) 20 image r.running rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base stage ((program base).evalInst instructions[20]! stage) (access base s n 20) at run
  have effect : (program base).evalInst instructions[20]! stage = flagsSelected base s final n := by
    change (program base).evalInst (.bCond .EQ 24) stage = _
    by_cases hit : (input s).flags n &&& 4#64 = 0#64 <;>
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, flagsSelected, flagsTested, stage,
        member, fanoutMask, hit, State.advancePC, State.setPC, site, address, BitVec.add_assoc]
  rwa [effect] at run

end Libp2p.FanoutClearTopic.ARM64
