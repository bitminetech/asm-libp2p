import Proofs.OnSentX86_64Resume

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {base : Val} {s t v : Cpu} {extent : Nat} {g : Conn.Geometry}

private theorem kept9 (s : Cpu) : kept (effect 9 s) = kept s := rfl
private theorem kept10 (s : Cpu) : kept (effect 10 s) = kept s := rfl
private theorem kept11 (s : Cpu) : kept (effect 11 s) = kept s := rfl
private theorem kept12 (s : Cpu) : kept (effect 12 s) = kept s := rfl
private theorem kept13 (s : Cpu) : kept (effect 13 s) = kept s := rfl
private theorem kept14 (s : Cpu) : kept (effect 14 s) = kept s := rfl
private theorem kept15 (s : Cpu) : kept (effect 15 s) = kept s := rfl
private theorem kept16 (s : Cpu) : kept (effect 16 s) = kept s := rfl
private theorem kept17 (s : Cpu) : kept (effect 17 s) = kept s := rfl

private theorem keptRip (s : Cpu) (p : Val) : kept (s.setRip p) = kept s := rfl

theorem hit (e : Entry base s extent g) (r : ReturnedLookup base s t g) (nonzero : lookupOffset s g ≠ 0) :
    ∃ v, Retires base (bodyEvents base s g) (select t) v ∧ Ready base s g v := by
  obtain ⟨_, pc9, live, mem, sp, slot⟩ := decision e r
  rw [if_neg nonzero] at pc9
  let off := lookupOffset s g + inflightField
  let value := subtract (wordsAt s off) (request s g).event.count
  have update : changed s g = some ⟨off, value⟩ := reference_hit rfl nonzero
  obtain ⟨_, _, _, _, fits⟩ := update_slot (input := request s g) (words := wordsAt s) update e.valid
  have inside : ∀ p, Span (stateWord s off) 8 p → Span s.regs.rdi extent p :=
    fun _ h => subspan (offset := off) fits h
  have old : t.mem.readSize .q (stateWord s off) = wordsAt s off :=
    returnedData r (fun p h => e.stateFrame p (inside p h))
  have count : t.mem.readSize .q (s.regs.rsi + 24#64) = (request s g).event.count :=
    returnedData r (fun p h => e.inputFrame p (subspan (offset := 24) (by decide) h))
  let a9 := select t
  have img : HasImage base a9.mem := mem.symm ▸ r.image
  let a10 := effect 9 a9
  let a11 := effect 10 a10
  let a12 := effect 11 a11
  let a13 := effect 12 a12
  let a14 := effect 13 a13
  let a15 := effect 14 a14
  let a16 := effect 15 a15
  let a17 := effect 16 a16
  let a18 := effect 17 a17
  let a19 := effect 18 a18
  have address : a10.regs.rax + 144#64 = stateWord s off := by
    change a9.regs.rax + a9.mem.readSize .q (a9.regs.rsp + 32) + 144#64 = _
    have root : a9.mem.readSize .q (a9.regs.rsp + 32) = s.regs.rdi := by
      rw [show a9.mem = _ from mem, show a9.regs.rsp = _ from sp]
      exact r.root
    rw [root, show a9.regs.rax = _ from slot, BitVec.add_comm _ s.regs.rdi]
    simp only [stateWord, off, inflightField, BitVec.ofNat_add, BitVec.add_assoc]
  have input : a11.regs.rsi = s.regs.rsi := by
    change a9.mem.readSize .q (a9.regs.rsp + 40) = _
    rw [show a9.mem = _ from mem, show a9.regs.rsp = _ from sp]
    exact r.input
  have before : a12.regs.rcx = wordsAt s off := by
    change a9.mem.readSize .q (a10.regs.rax + 144#64) = _
    rw [address, show a9.mem = _ from mem, old]
  have amount : a13.regs.rdx = (request s g).event.count := by
    change a9.mem.readSize .q (a11.regs.rsi + 24#64) = _
    rw [input, show a9.mem = _ from mem, count]
  have answer : a16.regs.rcx = value := by
    change a12.regs.rcx - (if Cc.a.eval (Flags.sub .q a13.regs.rdx a12.regs.rcx a13.flags)
      then a12.regs.rcx else a13.regs.rdx) = _
    rw [subtract_choice, before, amount]
  have written : a17.mem = t.mem.writeSize .q (stateWord s off) value := by
    change a9.mem.writeSize .q (a10.regs.rax + 144#64) a16.regs.rcx = _
    rw [address, answer, show a9.mem = _ from mem]
  have code : HasImage base a17.mem := by
    rw [written]
    exact image_agree (Agree.writeWord (fun _ _ => rfl)
      (fun p text h => e.stateWrapper p (inside p h) text)) r.image
  have ret : a17.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [written, readWord_disjoint, r.caller]
    intro p stack dat
    rw [stack_initial s] at stack
    exact e.stateFrame p (inside p dat) (subspan (offset := 128) (by decide) stack)
  have pc10 : a10.rip = site base 10 := by
    change a9.rip + 5#64 = _
    rw [show a9.rip = _ from pc9]
    simp [site, offsets, BitVec.add_assoc]
  have pc11 : a11.rip = site base 11 := by
    change a10.rip + 5#64 = _
    rw [pc10]
    simp [site, offsets, BitVec.add_assoc]
  have pc12 : a12.rip = site base 12 := by
    change a11.rip + 7#64 = _
    rw [pc11]
    simp [site, offsets, BitVec.add_assoc]
  have pc13 : a13.rip = site base 13 := by
    change a12.rip + 4#64 = _
    rw [pc12]
    simp [site, offsets, BitVec.add_assoc]
  have pc14 : a14.rip = site base 14 := by
    change a13.rip + 3#64 = _
    rw [pc13]
    simp [site, offsets, BitVec.add_assoc]
  have pc15 : a15.rip = site base 15 := by
    change a14.rip + 4#64 = _
    rw [pc14]
    simp [site, offsets, BitVec.add_assoc]
  have pc16 : a16.rip = site base 16 := by
    change a15.rip + 3#64 = _
    rw [pc15]
    simp [site, offsets, BitVec.add_assoc]
  have pc17 : a17.rip = site base 17 := by
    change a16.rip + 7#64 = _
    rw [pc16]
    simp [site, offsets, BitVec.add_assoc]
  have pc18 : a18.rip = site base 18 := by
    change a17.rip + 2#64 = _
    rw [pc17]
    simp [site, offsets, BitVec.add_assoc]
  have finish : a19 = a18.setRip (site base 20) := by
    change a18.setRipChecked (a18.rip + 2 + 5) = _
    have next : a18.rip + 2 + 5 = site base 20 := by
      rw [pc18]
      simp [site, offsets, BitVec.add_assoc]
    rw [next]
    simp [Cpu.setRipChecked, Cpu.setRip, e.onSentFinish]
  have edge9 : Step base a9 a10 (site base 9, [(false, stackWord s 32, 8)]) := by
    refine wrapper_step (s := a9) 9 img live pc9 (instructionEffect9 _ live) ?_
    change (a9.rip, [(false, a9.regs.rsp + 0#64 + 32#64, 8)]) = _
    rw [show a9.rip = _ from pc9, BitVec.add_zero, show a9.regs.rsp = _ from sp]
    rfl
  have edge10 : Step base a10 a11 (site base 10, [(false, stackWord s 40, 8)]) := by
    refine wrapper_step (s := a10) 10 img live pc10 (instructionEffect10 _ live) ?_
    change (a10.rip, [(false, a9.regs.rsp + 0#64 + 40#64, 8)]) = _
    rw [pc10, BitVec.add_zero, show a9.regs.rsp = _ from sp]
    rfl
  have edge11 : Step base a11 a12 (site base 11, [(false, stateWord s off, 8)]) := by
    refine wrapper_step (s := a11) 11 img live pc11 (instructionEffect11 _ live) ?_
    change (a11.rip, [(false, a10.regs.rax + 0#64 + 144#64, 8)]) = _
    rw [pc11, BitVec.add_zero, address]
  have edge12 : Step base a12 a13 (site base 12, [(false, s.regs.rsi + 24#64, 8)]) := by
    refine wrapper_step (s := a12) 12 img live pc12 (instructionEffect12 _ live) ?_
    change (a12.rip, [(false, a11.regs.rsi + 0#64 + 24#64, 8)]) = _
    rw [pc12, BitVec.add_zero, input]
  have edge13 : Step base a13 a14 (site base 13, []) := by
    refine wrapper_step (s := a13) 13 img live pc13 (instructionEffect13 _ live) ?_
    exact congrArg (fun p => (p, [])) pc13
  have edge14 : Step base a14 a15 (site base 14, []) := by
    refine wrapper_step (s := a14) 14 img live pc14 (instructionEffect14 _ live) ?_
    exact congrArg (fun p => (p, [])) pc14
  have edge15 : Step base a15 a16 (site base 15, []) := by
    refine wrapper_step (s := a15) 15 img live pc15 (instructionEffect15 _ live) ?_
    exact congrArg (fun p => (p, [])) pc15
  have edge16 : Step base a16 a17 (site base 16, [(true, stateWord s off, 8)]) := by
    refine wrapper_step (s := a16) 16 img live pc16 (instructionEffect16 _ live) ?_
    change (a16.rip, [(true, a10.regs.rax + 0#64 + 144#64, 8)]) = _
    rw [pc16, BitVec.add_zero, address]
  have edge17 : Step base a17 a18 (site base 17, []) := by
    refine wrapper_step (s := a17) 17 code live pc17 (instructionEffect17 _ live) ?_
    exact congrArg (fun p => (p, [])) pc17
  have edge18 : Step base a18 a19 (site base 18, []) := by
    refine wrapper_step (s := a18) 18 code live pc18 (instructionEffect18 _ live) ?_
    exact congrArg (fun p => (p, [])) pc18
  refine ⟨a19, ?_, ?_⟩
  · rw [bodyEvents, update]
    exact .next edge9 (.next edge10 (.next edge11 (.next edge12 (.next edge13 (.next edge14 (.next edge15 (.next edge16 (.next edge17 (.next edge18 (.done _))))))))))
  · rw [finish]
    refine ⟨rfl, sp, live, ?_, ret, code, ?_, ?_⟩
    · unfold changed at update
      rw [finalMemory, update]
      exact written.trans (congrArg (fun m : Mem => m.writeSize .q (stateWord s off) value) r.mem)
    · rw [update]
      rfl
    · exact (keptRip a18 _).trans ((kept17 a17).trans (
        (kept16 a16).trans (
        (kept15 a15).trans (
        (kept14 a14).trans (
        (kept13 a13).trans (
        (kept12 a12).trans (
        (kept11 a11).trans (
        (kept10 a10).trans (
        (kept9 a9).trans (
        (decision_kept r).trans (afterCall e r)))))))))))

end Libp2p.OnSent.X86_64
