import Proofs.StreamAppendX86_64Prefix

namespace Libp2p.StreamAppend.X86_64

open X86
open ShellSize.X86_64 (mov_store)
open VarintLength.X86_64 (writeN_outside)

set_option maxRecDepth 7000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def linkState (t : Cpu) (i : Input) (n : Nat) : Cpu :=
  ({t with mem := t.mem.writeSize .q (updatedLink i) i.incoming.offset}).setRip (address t.rip n)

def branchRoute (i : Input) : List Nat :=
  7 :: (if i.queue.isEmpty then [8,9] else [10])

structure Linked (i : Input) (s t : Cpu) : Prop where
  fields : PrefixResult i s {t with mem := s.mem}
  memory : t.mem = s.mem.writeSize .q (updatedLink i) i.incoming.offset

theorem imageAtWrite {base : Val} {i : Input} {s : Cpu} (e : Entry base i s) {m : Mem}
    (h : ImageLoaded base m) (w : Val × Val) (allowed : w ∈ writes i) :
    ImageLoaded base (m.writeSize .q w.1 w.2) := by
  unfold ImageLoaded at *
  rw [← h]
  unfold memoryImage
  apply List.map_congr_left
  intro n bound
  congr 1
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j bit hit
  have contained := writeSpan e.wellFormed allowed ⟨j,bit⟩
  have insideState : InBytes (address base n) i.state i.extent := by
    obtain ⟨k,hk,eq⟩ := contained
    exact ⟨⟨k,hk⟩,hit.trans eq⟩
  exact (e.owned _ insideState).1 ⟨⟨n,List.mem_range.mp bound⟩,rfl⟩

theorem indexed_store (t : Cpu) (live : t.ms = none) :
    step instructions[10]! t =
      ({t with mem := t.mem.writeSize .q (t.regs.rdi + t.regs.rcx) t.regs.rsi}).setRip (t.rip + 4#64) := by
  change step ⟨.mov .q (.mem {base := some .rdi, index := some .rcx}) (.reg .rsi),4⟩ t = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Ea.addr, Ea.offset, Scale.toVal]
  rfl

private theorem branchStep (t : Cpu) (live : t.ms = none)
    (canonicalTarget : canonical (t.rip + 2#64 + 6#64) = true) :
    step instructions[7]! t = t.setRip (if t.flags.zf then t.rip + 2#64 else t.rip + 2#64 + 6#64) := by
  change step ⟨.jcc .ne 6,2⟩ t = _
  cases h : t.flags.zf <;> simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, h, Cpu.setRipChecked, Cpu.setRip, canonicalTarget] <;> rfl

private theorem jumpStep (t : Cpu) (live : t.ms = none)
    (canonicalTarget : canonical (t.rip + 2#64 + 4#64) = true) :
    step instructions[9]! t = t.setRip (t.rip + 2#64 + 4#64) := by
  change step ⟨.jmp (.rel 4),2⟩ t = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, canonicalTarget] <;> rfl

theorem runBranch {base : Val} {i : Input} {s t : Cpu} (e : Entry base i s)
    (r : PrefixResult i s t) (pc : t.rip = site base 7) :
    Ready base i s.regs.rsp t (branchRoute i) ∧
    (replay t (branchRoute i)).rip = site base 11 ∧ Linked i s (replay t (branchRoute i)) := by
  have selected := r.selected.trans (queueEmpty e.wellFormed)
  have img : ImageLoaded base t.mem := r.memory.symm ▸ e.loaded
  have canonicalJump : canonical (t.rip + 2#64 + 6#64) = true := by
    rw [pc]
    simpa [site,offsets,BitVec.add_assoc] using e.codeCanonical ⟨35,by decide⟩
  have step7 := branchStep t r.live canonicalJump
  have w : (updatedLink i, i.incoming.offset) ∈ writes i := by simp [writes]
  have afterImg := imageAtWrite e img _ w
  cases tail : i.queue.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp tail
    have pick : t.flags.zf = true := by simpa [empty] using selected
    let a := t.setRip (t.rip + 2#64)
    let b := linkState a i 4
    let f := b.setRip (b.rip + 2#64 + 4#64)
    rw [pick] at step7
    have go7 : step instructions[7]! t = a := step7
    have link : updatedLink i = i.slot + 88#64 := by simp [updatedLink,tail,address,headOffset]
    have rd : a.regs.get .rdx = i.slot := r.slot
    have val : a.regs.get .rsi = i.incoming.offset := r.offset
    have go8 : step instructions[8]! a = b := by
      change step ⟨.mov .q (.mem {base := some .rdx, disp := 88}) (.reg .rsi),4⟩ a = _
      rw [mov_store a .rsi .rdx 88 4 r.live, rd, val]
      simp [b,linkState,link,address]
    have pcA : a.rip = site base 8 := by
      change t.rip + 2#64 = _
      rw [pc]
      simp [site,offsets,BitVec.add_assoc]
    have pcB : b.rip = site base 9 := by
      change a.rip + 4#64 = _
      rw [pcA]
      simp [site,offsets,BitVec.add_assoc]
    have pcF : f.rip = site base 11 := by
      change b.rip + 2#64 + 4#64 = _
      rw [pcB]
      simp [site,offsets,BitVec.add_assoc]
    have canonicalJumpEnd : canonical (b.rip + 2#64 + 4#64) = true := by
      change canonical f.rip = true
      rw [pcF]
      exact e.codeCanonical ⟨39,by decide⟩
    have go9 : step instructions[9]! b = f := jumpStep b r.live canonicalJumpEnd
    rw [show branchRoute i = [7,8,9] by simp [branchRoute,empty]]
    constructor
    · refine .next (by decide) img r.live pc (congrArg (fun p => (p,([] : List Access))) pc) ?_
      rw [go7]
      refine .next (by decide) img r.live pcA ?_ ?_
      · simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
          YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes,eventAt,data,pcA,rd,link]
      rw [go8]
      exact .next (by decide) afterImg r.live pcB
        (congrArg (fun p => (p,([] : List Access))) pcB) (.done _)
    · simp only [replay]
      rw [go7,go8,go9]
      exact ⟨pcF, ⟨⟨rfl,r.state,r.offset,r.slot,r.tail,r.count,r.length,r.selected,r.stack,r.live,r.kept,r.oracle,r.ambientEq⟩,
        congrArg (fun m => m.writeSize .q (updatedLink i) i.incoming.offset) r.memory⟩⟩
  | some chunk =>
    have notEmpty : i.queue.isEmpty = false := by cases h : i.queue <;> simp_all
    have pick : t.flags.zf = false := selected.trans notEmpty
    let a := t.setRip (t.rip + 2#64 + 6#64)
    let f := linkState a i 4
    rw [pick] at step7
    have go7 : step instructions[7]! t = a := step7
    have rdi : a.regs.get .rdi = i.state := r.state
    have rcx : a.regs.get .rcx = chunk.offset := by simpa [last,tail] using r.tail
    have link : updatedLink i = i.state + chunk.offset := by simp [updatedLink,tail,address,nextOffset]
    have go10 : step instructions[10]! a = f := by
      rw [indexed_store a r.live]
      have inReg : a.regs.rsi = i.incoming.offset := r.offset
      change ({ a with mem := a.mem.writeSize .q (a.regs.get .rdi + a.regs.get .rcx) (a.regs.rsi) }).setRip _ = _
      rw [rdi,rcx,inReg,← link]
      rfl
    have pcA : a.rip = site base 10 := by
      change t.rip + 2#64 + 6#64 = _
      rw [pc]
      simp [site,offsets,BitVec.add_assoc]
    have pcF : f.rip = site base 11 := by
      change a.rip + 4#64 = _
      rw [pcA]
      simp [site,offsets,BitVec.add_assoc]
    rw [show branchRoute i = [7,10] by simp [branchRoute,notEmpty]]
    constructor
    · refine .next (by decide) img r.live pc (congrArg (fun p => (p,([] : List Access))) pc) ?_
      rw [go7]
      refine .next (by decide) img r.live pcA ?_ (.done _)
      simp [observation,instructions,sites,YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes,Scale.toVal,eventAt,data,pcA,rdi,rcx,link]
    · simp only [replay]
      rw [go7,go10]
      exact ⟨pcF, ⟨⟨rfl,r.state,r.offset,r.slot,r.tail,r.count,r.length,r.selected,r.stack,r.live,r.kept,r.oracle,r.ambientEq⟩,
        congrArg (fun m => m.writeSize .q (updatedLink i) i.incoming.offset) r.memory⟩⟩

end Libp2p.StreamAppend.X86_64
