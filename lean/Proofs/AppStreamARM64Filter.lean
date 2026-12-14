import Proofs.AppStreamARM64Resume

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader.ARM64.Memory (Agree)
open Slot.ARM64 (x3 x4 x5)
open Handle.ARM64 (write load)
open VarintLength.ARM64 (compareFlags)

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

set_option maxRecDepth 6000
set_option maxHeartbeats 350000

def checkedOffset (base : Val) (s mid : State) (g : Geometry) : State :=
  let p := readOffset base s mid g
  p.setPC (site base (if live s g = 0 then 15 else 8))

theorem offsetNarrow {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : live s g < 2^64 := by
  by_cases absent : live s g = 0
  · simp [absent]
  · have inside := liveOffset_geometry e.valid (wordAt s) (handle s) absent
    have extentFits : extent ≤ 2^64 := by have := e.stateExtent; omega
    have monotone : live s g < live s g + Stream.stride := Nat.lt_add_of_pos_right (by decide)
    exact Nat.lt_of_lt_of_le monotone (Nat.le_trans inside.2 extentFits)

theorem testOffset {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    Step base (readOffset base s mid g) (checkedOffset base s mid g) (site base 7, []) := by
  let p := readOffset base s mid g
  have image : HasImage base p.mem := appImageAgree e.image (midAgree called e.appFrame)
  have run : p.status = .Running := called.status.trans e.running
  have pc : p.pc = site base 7 := rfl
  have word : p.readReg64 x5 = BitVec.ofNat 64 (live s g) := rfl
  have zero : p.readReg64 x5 = 0 ↔ live s g = 0 := by
    rw [word]
    constructor
    · intro h
      have n := congrArg BitVec.toNat h
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (offsetNarrow e)] using n
    · rintro h
      rw [h]
      rfl
  refine setupRetire (s := p) 7 image run pc (quietGrant rfl rfl) ?_ rfl
  change (program base).evalInst (.cbz .W64 false x5 32) p = _
  rw [zeroBranch, checkedOffset]
  by_cases absent : live s g = 0
  · rw [if_pos (zero.mpr absent), if_pos absent]
    have target : p.pc + 32 = site base 15 := by
      rw [pc, site, site, BitVec.add_assoc]
      rfl
    rw [target]
  · rw [if_neg (fun h => absent (zero.mp h)), if_neg absent]
    have target : p.pc + 4 = site base 8 := pc ▸ nextSite base 7
    have advance (q : State) : q.advancePC = q.setPC (q.pc + 4) := by cases q; rfl
    rw [advance, target]

def slotAddress (s : State) (g : Geometry) : Val :=
  node s + BitVec.ofNat 64 (live s g)

omit placement streamPlacement in
theorem slotFieldAddr (s : State) (g : Geometry) (field : Nat) :
    slotAddress s g + BitVec.ofNat 64 field =
      node s + BitVec.ofNat 64 (live s g + field) := by
  rw [slotAddress, BitVec.ofNat_add, BitVec.add_assoc]

theorem liveRead {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid)
    (liveSlot : live s g ≠ 0) (field : Nat) (fits : field + 8 ≤ Stream.stride) :
    mid.mem.canRead (slotAddress s g + BitVec.ofNat 64 field) 8 = true ∧
      mid.mem.read64 (slotAddress s g + BitVec.ofNat 64 field) = wordAt s (live s g + field) := by
  obtain ⟨_, inside⟩ := liveOffset_geometry e.valid (wordAt s) (handle s) liveSlot
  change live s g + Stream.stride ≤ extent at inside
  have fieldInside : live s g + field + 8 ≤ extent := by omega
  rw [slotFieldAddr]
  refine ⟨midCanRead called _ 8 (e.stateRead _ fieldInside), ?_⟩
  exact ((midAgree called e.stateFrame).subspan (offset := live s g + field) (size := 8) fieldInside).read64

def fieldState (base : Val) (s mid : State) (g : Geometry) : State :=
  let p := readOffset base s mid g
  { p with
    pc := site base 9
    regs := p.regs.write 3#5 (slotAddress s g) }

def kindState (base : Val) (s mid : State) (g : Geometry) : State :=
  let p := fieldState base s mid g
  { p with
    pc := site base 10
    regs := p.regs.write 6#5 (wordAt s (live s g + kindField)) }

def comparedState (base : Val) (s mid : State) (g : Geometry) : State :=
  let p := kindState base s mid g
  { p with
    pc := site base 11
    pstate := compareFlags (wordAt s (live s g + kindField)) applicationKind }

def afterKind (base : Val) (s mid : State) (g : Geometry) : State :=
  (comparedState base s mid g).setPC
    (site base (if wordAt s (live s g + kindField) = applicationKind then 12 else 14))

theorem formAddress {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) (present : live s g ≠ 0) :
    Step base (checkedOffset base s mid g) (fieldState base s mid g) (site base 8, []) := by
  let p := checkedOffset base s mid g
  have image : HasImage base p.mem := appImageAgree e.image (midAgree called e.appFrame)
  have run : p.status = .Running := called.status.trans e.running
  have pc : p.pc = site base 8 := by simp only [p, checkedOffset, if_neg present, State.setPC]
  have obs : observed p instructions[8]! = (site base 8, []) := by
    change (p.pc, []) = _
    rw [pc]
  have a : p.readReg64 x3 = node s := rfl
  have b : p.readReg64 x5 = BitVec.ofNat 64 (live s g) := rfl
  refine setupRetire (s := p) 8 image run pc (quietGrant (congrArg Prod.snd obs) rfl) ?_ obs
  change (program base).evalInst (.addSubShift .W64 .ADD x3 x3 x5 .LSL 0) p = _
  rw [addSlot, a, b]
  have advance : p.pc + 4#64 = site base 9 := pc ▸ nextSite base 8
  change { p with regs := p.regs.write 3#5 (slotAddress s g), pc := p.pc + 4#64 } = _
  rw [advance]
  simp only [p, checkedOffset, fieldState, State.setPC]

theorem readKind {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) (present : live s g ≠ 0) :
    Step base (fieldState base s mid g) (kindState base s mid g)
      (site base 9, [(node s + BitVec.ofNat 64 (live s g + kindField), 8, false)]) := by
  let p := fieldState base s mid g
  have image : HasImage base p.mem := appImageAgree e.image (midAgree called e.appFrame)
  have run : p.status = .Running := called.status.trans e.running
  have slot : p.readReg64 x3 = slotAddress s g := rfl
  have addr : p.readReg64 x3 + 32 = node s + BitVec.ofNat 64 (live s g + kindField) :=
    (congrArg (· + 32) slot).trans (slotFieldAddr _ _ _)
  obtain ⟨grant, word⟩ := liveRead e called present kindField (by decide)
  have grant' : p.mem.canRead (p.readReg64 x3 + 32) 8 = true := by rw [slot]; exact grant
  have obs : observed p instructions[9]! =
      (site base 9, [(node s + BitVec.ofNat 64 (live s g + kindField), 8, false)]) := by
    change (site base 9, [(p.readReg64 x3 + 32, 8, false)]) = _
    rw [addr]
  refine setupRetire (s := p) 9 image run rfl
    ⟨oneAccess (congrArg Prod.snd obs) (by rw [← addr]; exact grant'), fun h => nomatch h⟩ ?_ obs
  change (program base).evalInst (.ldr .W64 .X64 false x6 (.Offset x3 32)) p = _
  rw [wordLoad _ _ _ _ grant']
  have value : p.mem.read64 (p.readReg64 x3 + 32) = wordAt s (live s g + kindField) :=
    (congrArg (fun a => p.mem.read64 (a + 32)) slot).trans word
  rw [load, value]
  change { p with
    regs := p.regs.write 6#5 (wordAt s (live s g + kindField))
    pc := site base 9 + 4#64 } = _
  rw [nextSite]
  rfl

theorem compareKind {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    Step base (kindState base s mid g) (comparedState base s mid g) (site base 10, []) := by
  let p := kindState base s mid g
  have image : HasImage base p.mem := appImageAgree e.image (midAgree called e.appFrame)
  have run : p.status = .Running := called.status.trans e.running
  refine setupRetire (s := p) 10 image run rfl (quietGrant rfl rfl) ?_ rfl
  change (program base).evalInst (.addSubImm .W64 .SUBS .xzr x6 3 false) p = _
  rw [kindCompare]
  have word : p.readReg64 x6 = wordAt s (live s g + kindField) := rfl
  rw [word]
  change { p with
    pstate := compareFlags (wordAt s (live s g + kindField)) applicationKind
    pc := site base 10 + 4#64 } = _
  rw [nextSite]
  rfl

theorem branchKind {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    Step base (comparedState base s mid g) (afterKind base s mid g) (site base 11, []) := by
  let p := comparedState base s mid g
  have image : HasImage base p.mem := appImageAgree e.image (midAgree called e.appFrame)
  have run : p.status = .Running := called.status.trans e.running
  refine setupRetire (s := p) 11 image run rfl (quietGrant rfl rfl) ?_ rfl
  change (if !p.pstate.z then p.setPC (p.pc + 12#64) else p.advancePC) = _
  have flags : p.pstate = compareFlags (wordAt s (live s g + kindField)) applicationKind := rfl
  rw [flags, ShellSize.ARM64.compare_zero, afterKind]
  by_cases kind : wordAt s (live s g + kindField) = applicationKind
  · simp only [kind, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false, if_true]
    have next : p.pc + 4#64 = site base 12 := nextSite base 11
    have advance (q : State) : q.advancePC = q.setPC (q.pc + 4#64) := by cases q; rfl
    rw [advance, next]
  · have eq : (wordAt s (live s g + kindField) == applicationKind) = false :=
      Bool.eq_false_iff.mpr (fun h => kind (beq_iff_eq.mp h))
    rw [eq, if_neg kind]
    have target : p.pc + 12#64 = site base 14 := by
      change site base 11 + 12#64 = site base 14
      rw [site, site, BitVec.add_assoc]
      rfl
    simpa only [Bool.not_false, if_true] using congrArg p.setPC target

def flagState (base : Val) (s mid : State) (g : Geometry) : State :=
  let p := afterKind base s mid g
  { p with
    regs := p.regs.write 6#5 (wordAt s (live s g + flagsField))
    pc := site base 13 }

def afterFlags (base : Val) (s mid : State) (g : Geometry) : State :=
  (flagState base s mid g).setPC
    (site base (if reported (wordAt s (live s g + flagsField)) then 15 else 14))

theorem readFlags {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) (present : live s g ≠ 0)
    (app : wordAt s (live s g + kindField) = applicationKind) :
    Step base (afterKind base s mid g) (flagState base s mid g)
      (site base 12, [(node s + BitVec.ofNat 64 (live s g + flagsField), 8, false)]) := by
  let p := afterKind base s mid g
  have image : HasImage base p.mem := appImageAgree e.image (midAgree called e.appFrame)
  have run : p.status = .Running := called.status.trans e.running
  have pc : p.pc = site base 12 := by simp only [p, afterKind, app, if_true, State.setPC]
  have slot : p.readReg64 x3 = slotAddress s g := rfl
  have addr : p.readReg64 x3 + 24 = node s + BitVec.ofNat 64 (live s g + flagsField) :=
    (congrArg (· + 24) slot).trans (slotFieldAddr _ _ _)
  obtain ⟨grant, word⟩ := liveRead e called present flagsField (by decide)
  have grant' : p.mem.canRead (p.readReg64 x3 + 24) 8 = true := by rw [slot]; exact grant
  have obs : observed p instructions[12]! =
      (site base 12, [(node s + BitVec.ofNat 64 (live s g + flagsField), 8, false)]) := by
    change (p.pc, [(p.readReg64 x3 + 24, 8, false)]) = _
    rw [pc, addr]
  refine setupRetire (s := p) 12 image run pc
    ⟨oneAccess (congrArg Prod.snd obs) (by rw [← addr]; exact grant'), fun h => nomatch h⟩ ?_ obs
  change (program base).evalInst (.ldr .W64 .X64 false x6 (.Offset x3 24)) p = _
  rw [wordLoad _ _ _ _ grant', load]
  have value : p.mem.read64 (p.readReg64 x3 + 24) = wordAt s (live s g + flagsField) :=
    (congrArg (fun a => p.mem.read64 (a + 24)) slot).trans word
  rw [value]
  change { p with
    regs := p.regs.write 6#5 (wordAt s (live s g + flagsField))
    pc := p.pc + 4#64 } = _
  rw [pc, nextSite]
  rfl

theorem branchFlags {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    Step base (flagState base s mid g) (afterFlags base s mid g) (site base 13, []) := by
  let p := flagState base s mid g
  have image : HasImage base p.mem := appImageAgree e.image (midAgree called e.appFrame)
  have run : p.status = .Running := called.status.trans e.running
  refine setupRetire (s := p) 13 image run rfl (quietGrant rfl rfl) ?_ rfl
  change (program base).evalInst (.tbz .W32 true x6 7 8) p = _
  rw [reportBranch]
  have word : p.readReg64 x6 = wordAt s (live s g + flagsField) := rfl
  rw [word, afterFlags]
  by_cases report : reported (wordAt s (live s g + flagsField)) = true
  · rw [if_pos report, if_pos report]
    have next : p.pc + 8 = site base 15 := by
      change site base 13 + 8 = site base 15
      rw [site, site, BitVec.add_assoc]
      rfl
    rw [next]
  · rw [if_neg report, if_neg report]
    have next : p.pc + 4#64 = site base 14 := nextSite base 13
    have advance (q : State) : q.advancePC = q.setPC (q.pc + 4#64) := by cases q; rfl
    rw [advance, next]

end Libp2p.AppStream.ARM64
