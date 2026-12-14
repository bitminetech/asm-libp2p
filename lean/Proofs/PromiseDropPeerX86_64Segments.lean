import Proofs.PromiseDropPeerX86_64Path

namespace Libp2p.PromiseDropPeer.X86_64
open X86
open PeerOther.X86_64 (load cmp branch zero)
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

private theorem equality_flag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

private theorem zf_q (f : Flags) (a b : Val) :
    (Flags.sub .q a b f).zf = decide (a = b) := equality_flag f a b

private theorem zf_logic (f : Flags) (af : Bool) (a : Val) :
    (Flags.logic .q a af f).zf = decide (a = 0#64) := by
  simp only [Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

private theorem delta : 44#64 + backDelta = 18#64 := by decide +kernel

def prefixSites (hit : Bool) : List Nat :=
  [4,5,6,7] ++ (if hit then [8] else [])

set_option linter.unusedSimpArgs false in
theorem checkRow {r : Rights} {b : Val} {s : Cpu}
    (pc : s.rip = b + 18#64) (live : s.ms = none)
    (image : ImageLoaded b s.mem) (targets : Branches b)
    (read : r.read s.regs.rax 8) (store : r.write s.regs.rax 8)
    (_stored : ImageLoaded b (s.mem.writeSize .q s.regs.rax vacant))
    (positive : s.regs.rcx ≠ 0#64) :
    let hit := s.mem.readSize .q s.regs.rax == s.regs.rsi
    let path := prefixSites hit
    let t := roll s path
    Located r b s path ∧ eventPath s path = (rowTrace b s.regs.rax hit).take path.length ∧
      t.rip = b + 35#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = s.regs.rax ∧ t.regs.rcx = s.regs.rcx ∧
      t.regs.rsi = s.regs.rsi ∧
      t.mem = (if hit then s.mem.writeSize .q s.regs.rax vacant else s.mem) := by
  have adv := targets.advance
  have loop := targets.loop
  by_cases hit : s.regs.rsi = s.mem.readSize .q s.regs.rax
  · have sat : (s.mem.readSize .q s.regs.rax == s.regs.rsi) = true := beq_iff_eq.mpr hit.symm
    simp only [sat]
    simp [prefixSites, roll, Located, offsets, permits, eventPath, observationAt, rowTrace,
      sites, instructions, stepEffect, stepEffectWith, branch, cmp, Cc.eval, Cpu.setFlags,
      Cpu.setReg, Cpu.undefBit, Cpu.setRip, Cpu.setRipChecked, Regs.set, Value.writeView,
      pc, live, positive, zf_logic, zf_q, hit, image, read, store, BitVec.add_assoc,
      delta, adv, loop]
  · have sat : (s.mem.readSize .q s.regs.rax == s.regs.rsi) = false := beq_eq_false_iff_ne.mpr (Ne.symm hit)
    simp only [sat]
    simp [prefixSites, roll, Located, offsets, permits, eventPath, observationAt, rowTrace,
      sites, instructions, stepEffect, stepEffectWith, branch, cmp, Cc.eval, Cpu.setFlags,
      Cpu.setReg, Cpu.undefBit, Cpu.setRip, Cpu.setRipChecked, Regs.set, Value.writeView,
      pc, live, positive, zf_logic, zf_q, hit, image, read, BitVec.add_assoc, delta, adv, loop]


private theorem jumpAtWith (s : Cpu) (b back : Val)
    (pc : s.rip = b + 42#64) (target : canonical (b + 18#64) = true)
    (disp : 44#64 + back = 18#64) :
    stepEffectWith back s 11 = s.setRip (b + 18#64) := by
  simp [stepEffectWith, Cpu.setRipChecked, Cpu.setRip, pc, BitVec.add_assoc, disp, target]

private theorem jumpAt (s : Cpu) (b : Val)
    (pc : s.rip = b + 42#64) (target : canonical (b + 18#64) = true) :
    stepEffect s 11 = s.setRip (b + 18#64) := jumpAtWith s b backDelta pc target delta

private theorem lastJump (s : Cpu) (b : Val) (r : Rights)
    (pc : s.rip = b + 42#64) (target : canonical (b + 18#64) = true)
    (live : s.ms = none) (image : ImageLoaded b s.mem) :
    Located r b s [11] ∧ eventPath s [11] = [⟨b + 42,2,none,none⟩] ∧
    roll s [11] = s.setRip (b + 18#64) := by
  refine ⟨⟨by decide,pc,True.intro,image,live,True.intro⟩,?_,?_⟩
  · simp [eventPath, observationAt, instructions, sites, pc]
  · rw [roll,roll,jumpAt s b pc target]

set_option linter.unusedSimpArgs false in
private theorem advancePair (s : Cpu) (b : Val) (r : Rights)
    (pc : s.rip = b + 35#64) (live : s.ms = none)
    (image : ImageLoaded b s.mem) :
    let u := roll s [9,10]
    Located r b s [9,10] ∧ eventPath s [9,10] = [⟨b+35,4,none,none⟩, ⟨b+39,3,none,none⟩] ∧
    u.rip = b + 42#64 ∧ u.ms = none ∧ u.regs.rsp = s.regs.rsp ∧
    u.regs.rax = s.regs.rax + 56 ∧ u.regs.rcx = s.regs.rcx - 1 ∧
    u.regs.rsi = s.regs.rsi ∧ u.mem = s.mem := by
  simp [roll, Located, offsets, permits, eventPath, observationAt, sites, instructions,
    stepEffect, stepEffectWith, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Regs.set, Value.writeView, pc, live, image, BitVec.add_assoc]

theorem moveRow {r : Rights} {b : Val} {s : Cpu}
    (pc : s.rip = b + 35#64) (live : s.ms = none)
    (image : ImageLoaded b s.mem) (targets : Branches b) :
    let t := roll s [9,10,11]
    Located r b s [9,10,11] ∧
      eventPath s [9,10,11] = [⟨b+35,4,none,none⟩, ⟨b+39,3,none,none⟩, ⟨b+42,2,none,none⟩] ∧
      t.rip = b + 18#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = s.regs.rax + 56 ∧ t.regs.rcx = s.regs.rcx - 1 ∧
      t.regs.rsi = s.regs.rsi ∧ t.mem = s.mem := by
  obtain ⟨loc,out,atU,ok,sp,addr,count,key,mem⟩ := advancePair s b r pc live image
  have loaded : ImageLoaded b (roll s [9,10]).mem := by rwa [mem]
  obtain ⟨last,tail,jump⟩ := lastJump _ b r atU targets.loop ok loaded
  refine ⟨loc.append last,?_,?_⟩
  · rw [show [9,10,11] = [9,10] ++ [11] by rfl,eventPath_append,out,tail]
    rfl
  · rw [show [9,10,11] = [9,10] ++ [11] by rfl,roll_append,jump]
    exact ⟨rfl,ok,sp,addr,count,key,mem⟩

def sitesFor (hit : Bool) : List Nat := prefixSites hit ++ [9,10,11]

set_option linter.unusedSimpArgs false in
theorem advance {r : Rights} {b : Val} {s : Cpu}
    (pc : s.rip = b + 18#64) (live : s.ms = none)
    (image : ImageLoaded b s.mem) (targets : Branches b)
    (read : r.read s.regs.rax 8) (store : r.write s.regs.rax 8)
    (stored : ImageLoaded b (s.mem.writeSize .q s.regs.rax vacant))
    (positive : s.regs.rcx ≠ 0#64) :
    let hit := s.mem.readSize .q s.regs.rax == s.regs.rsi
    let path := sitesFor hit
    let t := roll s path
    Located r b s path ∧ eventPath s path = rowTrace b s.regs.rax hit ∧
      t.rip = b + 18#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = s.regs.rax + 56 ∧ t.regs.rcx = s.regs.rcx - 1 ∧
      t.regs.rsi = s.regs.rsi ∧
      t.mem = (if hit then s.mem.writeSize .q s.regs.rax vacant else s.mem) := by
  let hit := s.mem.readSize .q s.regs.rax == s.regs.rsi
  let t := roll s (prefixSites hit)
  obtain ⟨first,front,atNext,ok,stack,addr,count,key,mem⟩ :=
    checkRow pc live image targets read store stored positive
  have loaded : ImageLoaded b t.mem := by
    change t.mem = _ at mem
    rw [mem]
    split <;> assumption
  obtain ⟨last,tail,endPC,endLive,sp,next,dec,k,m⟩ := moveRow (r := r) atNext ok loaded targets
  change Located r b s (prefixSites hit ++ [9,10,11]) ∧ _
  refine ⟨first.append last,?_,?_⟩
  · rw [sitesFor,eventPath_append,front,tail]
    cases h : (s.mem.readSize .q s.regs.rax == s.regs.rsi) <;> rfl
  · rw [sitesFor,roll_append]
    exact ⟨endPC,endLive,sp.trans stack,next.trans (by rw [addr]),dec.trans (by rw [count]),k.trans key,m.trans mem⟩

set_option linter.unusedSimpArgs false in
theorem leave {r : Rights} {b : Val} {s : Cpu}
    (pc : s.rip = b + 18#64) (live : s.ms = none) (image : ImageLoaded b s.mem)
    (targets : Branches b) (read : r.read s.regs.rsp 8)
    (ret : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (empty : s.regs.rcx = 0#64) :
    let path := [4,5,12,13]
    let t := roll s path
    Located r b s path ∧ eventPath s path = scanTrace s.mem b s.regs.rsp s.regs.rsi s.regs.rax 0 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.regs.rax = 0 ∧ t.mem = s.mem := by
  have finish := targets.finish
  simp [roll, Located, offsets, permits, eventPath, observationAt, scanTrace, sites, instructions,
    stepEffect, stepEffectWith, branch, zero, Cc.eval, Cpu.setFlags, Cpu.setReg, Cpu.undefBit,
    Cpu.setRip, Cpu.setRipChecked, Regs.set, Value.writeView, pc, live, empty, zf_logic,
    image, read, BitVec.add_assoc, finish, ret]
  decide +kernel

end Libp2p.PromiseDropPeer.X86_64
