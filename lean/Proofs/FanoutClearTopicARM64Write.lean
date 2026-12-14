import Proofs.FanoutClearTopicARM64Apply
import Proofs.FanoutClearTopicARM64Scratch

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem returnedWritable {base : Addr} {s t final : State} {n : Nat}
    (h : Header base s t n) (r : Returned base s t final n) (a : Addr) (width : Nat) :
    final.mem.canWrite a width = s.mem.canWrite a width := by
  rw [r.memory]
  unfold g writtenIndices
  simp only [Memory.write64, Memory.canWrite, VarintLength.ARM64.write8_allPerm]
  change t.mem.canWrite a width = _
  rw [h.memory, activeCanWrite]
  rfl

theorem storeWord {base : Addr} {before : State} (i : Fin 33)
    (reg src : Reg) (displacement : Addr) (addr value next : Addr)
    (ins : instructions[i.val]! = .str .X64 src (.Offset reg displacement))
    (nonStack : reg ≠ .sp) (pc : before.pc = site base i.val) (nextPC : before.pc + 4#64 = next)
    (pointer : before.readReg64 reg + displacement = addr) (word : before.readReg64 src = value)
    (grant : before.mem.canWrite addr 8 = true) (image : HasImage base before.mem)
    (running : before.status = .Running) :
    Step base before ((before.setMem (before.mem.write64 addr value)).setPC next)
      (site base i.val, [(addr, 8, true)]) := by
  have obs : observed before instructions[i.val]! = (site base i.val, [(addr, 8, true)]) := by
    rw [ins]
    change (before.pc, [((evalAddrMode before (.Offset reg displacement)).1, 8, true)]) = _
    simp [evalAddrMode, pc, pointer]
  have permitted : granted before instructions[i.val]! := by
    constructor
    · intro a width write seen
      change (a,width,write) ∈ (observed before instructions[i.val]!).2 at seen
      rw [obs] at seen
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
      obtain ⟨rfl,rfl,rfl⟩ := seen
      exact grant
    · rw [ins]
      exact fun impossible => (nonStack impossible).elim
  have run := wrapperStep i image running pc permitted
  change Step base before ((program base).evalInst instructions[i.val]! before)
    (observed before instructions[i.val]!) at run
  rw [obs, ins] at run
  have effect : (program base).evalInst (.str .X64 src (.Offset reg displacement)) before =
      (before.setMem (before.mem.write64 addr value)).setPC next := by
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, nonStack, pointer, word, grant, Memory.writeSized,
      State.advancePC, State.setMem, State.setPC, nextPC]
  rwa [effect] at run

def flagCleared (base : Addr) (s final : State) (n : Nat) : State :=
  ((flagsSelected base s final n).writeReg64 x9 (clear ((input s).flags n))).setPC (site base 22)

def flagStored (base : Addr) (s final : State) (n : Nat) : State :=
  let stage := flagCleared base s final n
  (stage.setMem (stage.mem.write64 ((input s).flagsAddress n) (clear ((input s).flags n)))).setPC (site base 23)

theorem clearFlag {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (hit : member ((input s).flags n) = true) :
    Step base (flagsSelected base s final n) (flagCleared base s final n) (access base s n 21) := by
  let stage := flagsSelected base s final n
  have image : HasImage base stage.mem := by change HasImage base final.mem; exact returnedImage e h r
  have pc : stage.pc = site base 21 := by simp [stage, flagsSelected, State.setPC, hit]
  have run := wrapperStep (s := stage) 21 image r.running pc
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base stage ((program base).evalInst instructions[21]! stage) (stage.pc, []) at run
  have effect : (program base).evalInst instructions[21]! stage = flagCleared base s final n := by
    change (program base).evalInst (.logicalImm .W64 .AND x9 x9 0xfffffffffffffffb) stage = _
    have flags : stage.readReg .W64 x9 = (input s).flags n := rfl
    have next : stage.pc + 4#64 = site base 22 := by
      rw [pc]
      simp [site, address, BitVec.add_assoc]
    change _ = (stage.writeReg64 x9 (clear ((input s).flags n))).setPC (site base 22)
    simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.advancePC,
      State.setPC, State.writeReg, State.writeReg64, flags, next, clear, fanoutMask]
  rw [effect, pc] at run
  exact run

theorem storeFlag {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    Step base (flagCleared base s final n) (flagStored base s final n) (access base s n 22) := by
  let stage := flagCleared base s final n
  have w : stage.mem.canWrite ((input s).flagsAddress n) 8 = true := by
    change final.mem.canWrite _ _ = _
    rw [returnedWritable h r]
    exact e.flagsWritable n valid
  have image : HasImage base stage.mem := by change HasImage base final.mem; exact returnedImage e h r
  have pc : stage.pc + 4#64 = site base 23 := by
    change site base 22 + 4#64 = site base 23
    simp [site, address, BitVec.add_assoc]
  have pointer : stage.readReg64 .x0 + 0#64 = (input s).flagsAddress n := by
    change (input s).flagsAddress n + 0#64 = _
    exact BitVec.add_zero _
  exact storeWord (before := stage) 22 .x0 x9 0 _ _ _ rfl (by decide) rfl pc pointer rfl w image r.running

def countRead (base : Addr) (s final : State) (n : Nat) : State :=
  ((flagStored base s final n).writeReg64 x9 (BitVec.ofNat 64 ((input s).remaining n))).setPC (site base 24)

def countSubtracted (base : Addr) (s final : State) (n : Nat) : State :=
  ((countRead base s final n).writeReg64 x9 (BitVec.ofNat 64 ((input s).remaining (n+1)))).setPC (site base 25)

def countStored (base : Addr) (s final : State) (n : Nat) : State :=
  let stage := countSubtracted base s final n
  (stage.setMem (stage.mem.write64 (input s).countAddress (BitVec.ofNat 64 ((input s).remaining (n+1))))).setPC (site base 26)

theorem flagImage {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n)
    (valid : n < (input s).peers) :
    HasImage base (flagStored base s final n).mem := by
  change HasImage base (final.mem.write64 ((input s).flagsAddress n) _)
  apply wrapperImage _ (returnedImage e h r)
  refine (show MplexHeader.ARM64.Memory.Agree final.mem final.mem base 132 from fun _ _ => rfl).write64 ?_
  intro a text flag
  exact e.stateCode a (subspan (flagsFits e.geometry valid) flag) text

theorem loadCount {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    Step base (flagStored base s final n) (countRead base s final n) (access base s n 23) := by
  let stage := flagStored base s final n
  have countAddr : stage.readReg64 x20 + 296#64 = (input s).countAddress := by
    change final.readReg64 x20 + 296#64 = _
    rw [r.topicAddress]
    simp [Input.countAddress, fanoutCountField, address, BitVec.ofNat_add, BitVec.add_assoc]
  have can : stage.mem.canRead (input s).countAddress 8 = true := by
    change (final.mem.write64 ((input s).flagsAddress n) _).canRead _ _ = _
    apply MplexHeader.ARM64.Memory.write64_canRead
    apply returnedReadable h r
    exact e.stateReadable _ _ (countFits e.geometry)
  have separate : Disjoint (input s).countAddress 8 ((input s).flagsAddress n) 8 := by
    have span := e.geometry.stateSpan
    rcases countOutsideRow e.geometry valid with earlier | later
    · exact distinctOffsets earlier (by have := flagsFits e.geometry valid; omega)
    · intro a count flags
      exact distinctOffsets later (by have := countFits e.geometry; omega) a flags count
  have word : stage.mem.read64 (input s).countAddress = BitVec.ofNat 64 ((input s).remaining n) :=
    ((show MplexHeader.ARM64.Memory.Agree final.mem final.mem (input s).countAddress 8 from fun _ _ => rfl).write64
      (value := clear ((input s).flags n)) separate).read64.trans (returnedCount e h r)
  have pc : stage.pc = site base 23 := rfl
  have obs : observed stage instructions[23]! = access base s n 23 := by
    change (stage.pc, [((evalAddrMode stage (.Offset x20 296)).1, 8, false)]) = _
    simp [access, pc, evalAddrMode, countAddr]
  have grant : granted stage instructions[23]! := by
    constructor
    · intro a width write seen
      change (a,width,write) ∈ (observed stage instructions[23]!).2 at seen
      rw [obs] at seen
      simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
      obtain ⟨rfl,rfl,rfl⟩ := seen
      exact can
    · intro impossible
      contradiction
  have run := wrapperStep (s := stage) 23 (flagImage e h r valid) r.running pc grant
  change Step base stage ((program base).evalInst instructions[23]! stage) (observed stage instructions[23]!) at run
  rw [obs] at run
  have effect : (program base).evalInst instructions[23]! stage = countRead base s final n := by
    change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset x20 296)) stage = _
    have next : stage.pc + 4#64 = site base 24 := by rw [pc]; simp [site, address, BitVec.add_assoc]
    change _ = (stage.writeReg64 x9 (BitVec.ofNat 64 ((input s).remaining n))).setPC (site base 24)
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, countAddr, can, word, Memory.readSized, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, next]
  rwa [effect] at run

theorem subtractCount {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n)
    (valid : n < (input s).peers) (hit : member ((input s).flags n) = true) :
    Step base (countRead base s final n) (countSubtracted base s final n) (access base s n 24) := by
  let stage := countRead base s final n
  have img : HasImage base stage.mem := by change HasImage base (flagStored base s final n).mem; exact flagImage e h r valid
  have run := wrapperStep (s := stage) 24 img r.running rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base stage ((program base).evalInst instructions[24]! stage) (access base s n 24) at run
  have effect : (program base).evalInst instructions[24]! stage = countSubtracted base s final n := by
    change (program base).evalInst (.addSubImm .W64 .SUB x9 x9 1 false) stage = _
    have known : stage.readReg .W64 x9 = BitVec.ofNat 64 ((input s).remaining n) := rfl
    have next : stage.pc + 4#64 = site base 25 := by
      change site base 24 + 4#64 = site base 25
      simp [site, address, BitVec.add_assoc]
    change _ = (stage.writeReg64 x9 (BitVec.ofNat 64 ((input s).remaining (n+1)))).setPC (site base 25)
    simp [Program.evalInst, execInstWithSvc, evalAddSub, AddWithCarry64, known, State.advancePC,
      State.writeReg, State.writeReg64, State.setPC, next, RegFile.write, BitVec.setWidth_add]
    have decrement := remainingDecrement valid hit
    rw [← decrement, ← BitVec.add_assoc]
    rw [BitVec.sub_eq_add_neg, BitVec.add_comm]
    rfl
  rwa [effect] at run

theorem storeCount {base : Addr} {s t final : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t final n) (valid : n < (input s).peers) :
    Step base (countSubtracted base s final n) (countStored base s final n) (access base s n 25) := by
  let stage := countSubtracted base s final n
  have w : stage.mem.canWrite (input s).countAddress 8 = true := by
    change (final.mem.write64 ((input s).flagsAddress n) _).canWrite _ _ = _
    simp only [Memory.write64, Memory.canWrite, VarintLength.ARM64.write8_allPerm]
    change final.mem.canWrite _ _ = _
    rw [returnedWritable h r]
    exact e.countWritable
  have img : HasImage base stage.mem := by change HasImage base (flagStored base s final n).mem; exact flagImage e h r valid
  have pc : stage.pc + 4#64 = site base 26 := by
    change site base 25 + 4#64 = site base 26
    simp [site, address, BitVec.add_assoc]
  have pointer : stage.readReg64 x20 + 296#64 = (input s).countAddress := by
    change final.readReg64 x20 + 296#64 = _
    rw [r.topicAddress]
    simp [Input.countAddress, fanoutCountField, address, BitVec.ofNat_add, BitVec.add_assoc]
  exact storeWord (before := stage) 25 x20 x9 296 _ _ _ rfl (by decide) rfl pc pointer rfl w img r.running

end Libp2p.FanoutClearTopic.ARM64
