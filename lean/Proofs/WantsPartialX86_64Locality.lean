import Proofs.WantsPartialX86_64SuffixSteps
import Proofs.PartialFlagsX86_64Locality
import Proofs.TopicAtX86_64Concurrency
import Proofs.MplexHeaderX86_64Concurrency

namespace Libp2p.WantsPartial.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (RelatedPatch ReadEq StateEq may_readN writeN_commute)

set_option linter.unusedSimpArgs false

macro "mplexLocal " decl:ident : term => do
  let pre := Lean.Name.num `_private.Proofs.MplexHeaderX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.MplexHeader.X86_64 ++ decl.getId))

macro "topic_replay" : term => do
  let pre := Lean.Name.num `_private.Proofs.TopicAtX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.TopicAt.X86_64.step_replay))

def EventSafe (e : Event) (a : Addr) : Prop :=
  ∀ w p n, (w,p,n) ∈ e.2 → ∀ i < n, p + BitVec.ofNat 64 i ≠ a

def CodeSafe (base a : Addr) : Prop :=
  ¬ Span base image.length a ∧
  ¬ Span (flagsEntry base) PartialFlags.X86_64.image.length a ∧
  ¬ Span (topicEntry base) TopicAt.X86_64.image.length a

private theorem peer_load {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (dst src : GPR) (d : Val) (n : Nat)
    (away : ∀ j < 8, s.regs.get src + d + BitVec.ofNat 64 j ≠ a) :
    let i : Instr := ⟨.mov .q (.reg dst) (.mem {base := some src, disp := d}), n⟩
    RelatedPatch (step i s) (step i t) a b := by
  let m := t.mem
  have same : m.readSize .q (s.regs.get src + d) = s.mem.readSize .q (s.regs.get src + d) := by
    apply may_readN
    intro j hj
    rw [related.2, Mem.read_write_ne _ _ _ _ (away j hj)]
  simp only
  rw [related.1]
  have preserved :
      step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := d}), n⟩ {s with mem := m} =
        {step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := d}), n⟩ s with mem := m} := by
    simp only [Regs.get] at same
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Cpu.getReg, Value.writeView, same]
  rw [preserved]
  refine ⟨rfl, ?_⟩
  change ReadEq m ((step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := d}), n⟩ s).mem.write a b)
  rw [(QClose.X86_64.load_word s running dst src d n).2.1]
  exact related.2

private theorem peer_store {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (ea : Ea)
    (plain : ea.lock = false) (word : Val) (src : Operand) (width : Nat)
    (source : ∀ m, ({s with mem := m} : Cpu).readOperand .q (s.rip + BitVec.ofNat 64 width) src = word)
    (nomem : src.isMem = false)
    (away : ∀ i < 8, ea.addr s (s.rip + BitVec.ofNat 64 width) + BitVec.ofNat 64 i ≠ a) :
    let i : Instr := ⟨.mov .q (.mem ea) src, width⟩
    RelatedPatch (step i s) (step i t) a b := by
  let m := t.mem
  rw [related.1]
  simp only
  have memory : ReadEq m (s.mem.write a b) := related.2
  have run (m : Mem) : step ⟨.mov .q (.mem ea) src, width⟩ {s with mem := m} =
      {s with
        rip := s.rip + BitVec.ofNat 64 width,
        mem := m.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 width)) word} := by
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    have unlocked : src.locked = false := by
      cases src <;> simp [Operand.isMem, Operand.locked] at nomem ⊢
    have wf : wellFormed2 (.mem ea) src = true := by simp [wellFormed2, nomem, show (Operand.mem ea).isMem = true from rfl]
    simp [step, Cpu.stopped, Op.lockIllegal, running, wf, unlocked, show (Operand.mem ea).locked = ea.lock from rfl,
      plain, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, source, Size.mask,
      Value.trunc, mask]
    have v := source m
    rw [running] at v
    rw [v]
    cases ea.seg <;> rfl
  have origin : {s with mem := s.mem} = s := rfl
  rw [← origin, run, run]
  exact ⟨rfl, writeN_commute memory _ _ 8 (fun i hi hit => away i hi hit.symm)⟩

private theorem fetch_peer {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (outside : ¬ Span base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (fun hit => outside ⟨i, List.mem_range.mp member, hit.symm⟩)]
  unfold fetch
  rw [pc, bytes]

private theorem observation_mem (s : Cpu) (m : Mem) (inst : Instr) :
    observation {s with mem := m} inst = observation s inst := by
  cases inst with
  | mk op width => cases op <;> rfl


private theorem add_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step instructions[12]! s) (step instructions[12]! t) a b := by
  let m := t.mem
  have same : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    apply may_readN
    intro j hj
    rw [related.2, Mem.read_write_ne _ _ _ _ (away j hj)]
  rw [related.1]
  have shape : instructions[12]! = (⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ : Instr) := rfl
  rw [shape]
  have preserved :
      step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ {s with mem := m} =
        {step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s with mem := m} := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Ea.addr, Ea.offset, Regs.get, Cpu.getReg, Value.writeView, same]
  rw [preserved]
  exact ⟨rfl, by rw [← shape, (add_state s running).2.1]; exact related.2⟩

set_option maxHeartbeats 9000000 in
private theorem instruction_patch {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (i : Fin 24)
    (apart : EventSafe (observation s instructions[i.val]!) a) :
    RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! t) a b := by
  obtain ⟨i, bound⟩ := i
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (mplexLocal peer_neutral) related running .rsp false 40
  · apply peer_store related running {base := some .rsp, disp := 0}
      rfl s.regs.rdi (.reg .rdi) 4 (by intro m; simp [Cpu.readOperand, Cpu.getReg, Regs.get]) rfl
    apply apart true _ 8
    simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl
  · apply (mplexLocal peer_spill) related running .rsi 8 5
    intro j jn
    exact (apart true (s.regs.rsp + 8#64) 8 (by
  simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl) j jn).symm
  · apply (mplexLocal peer_spill) related running .rdx 16 5
    intro j jn
    exact (apart true (s.regs.rsp + 16#64) 8 (by
  simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
        YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl) j jn).symm
  · rw [related.1]
    simp [instructions, sites, stack, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Flags.shiftCount, Regs.get]
    exact ⟨rfl, related.2⟩
  · apply (mplexLocal peer_call) related running (-124)
    intro j jn
    exact (apart true (s.regs.rsp - 8#64) 8 List.mem_cons_self j jn).symm
  · apply peer_load related running .rdi .rsp 0 4
    apply apart false _ 8
    simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl
  · apply peer_load related running .rsi .rsp 8 5
    apply apart false _ 8
    simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl
  · exact (mplexLocal peer_neutral) related running .rsi true 8
  · rw [related.1]
    simp [instructions, sites, stack, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Flags.shiftCount, Regs.get]
    exact ⟨rfl, related.2⟩
  · apply (mplexLocal peer_call) related running (-22979)
    intro j jn
    exact (apart true (s.regs.rsp - 8#64) 8 List.mem_cons_self j jn).symm
  · apply peer_load related running .rax .rsp 32 5
    apply apart false _ 8
    simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl
  · apply add_peer related running
    apply apart false s.regs.rsp 8
    simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl
  · apply peer_load related running .rax .rax 8 4
    apply apart false _ 8
    simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl
  · rw [related.1]
    simp [instructions, sites, stack, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Flags.shiftCount, Regs.get]
    exact ⟨rfl, related.2⟩
  · apply peer_load related running .rcx .rsp 24 5
    apply apart false _ 8
    simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl
  · rw [related.1]
    simp [instructions, sites, stack, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Flags.shiftCount, Regs.get]
    exact ⟨rfl, related.2⟩
  · rw [related.1]
    simp [instructions, sites, stack, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Flags.shiftCount, Regs.get]
    exact ⟨rfl, related.2⟩
  · rw [related.1]
    simp [instructions, sites, stack, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Flags.shiftCount, Regs.get]
    exact ⟨rfl, related.2⟩
  · apply peer_load related running .rdx .rsp 16 5
    apply apart false _ 8
    simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl
  · apply peer_store related running {base := some .rdx}
      rfl s.regs.rax (.reg .rax) 3 (by intro m; simp [Cpu.readOperand, Cpu.getReg, Regs.get]) rfl
    apply apart true _ 8
    simp [observation, TopicAt.X86_64.observation, instructions, sites, stack,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl
  · rw [related.1]
    simp [instructions, sites, stack, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Flags.shiftCount, Regs.get]
    exact ⟨rfl, related.2⟩
  · exact (mplexLocal peer_neutral) related running .rsp true 40
  · exact (mplexLocal peer_return) related running (apart false s.regs.rsp 8 List.mem_cons_self)

theorem Step.patch {rights : Rights} {base : Addr} {s t patched : Cpu} {event : Event}
    {a : Addr} {b : BitVec 8} (current : Step rights base s t event)
    (related : RelatedPatch s patched a b) (code : CodeSafe base a) (data : EventSafe event a) :
    ∃ next, Step rights base patched next event ∧ RelatedPatch t next a b := by
  cases current with
  | wrapper i running pc fetched grant execute =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have samePC := congrArg Cpu.rip related.1
    have fetched' := (fetch_peer related code.1).trans fetched
    have observed : observation patched instructions[i.val]! = observation s instructions[i.val]! := by
      rw [related.1, observation_mem]
    refine ⟨step instructions[i.val]! patched, ?_, instruction_patch related running i data⟩
    rw [← observed]
    exact .wrapper i running' (samePC.trans pc) fetched' (observed.symm ▸ grant)
      (fun j => samePC.symm ▸ execute j)
  | flags i running span fetched allowed exec =>
    have regs := (congrArg Cpu.regs related.1).trans (rfl : s.regs = s.regs)
    have pc := (congrArg Cpu.rip related.1).trans (rfl : s.rip = s.rip)
    have allowed' := (PartialFlags.X86_64.permits_same regs i.val).symm ▸ allowed
    have outside : PartialFlags.X86_64.SparesImage (flagsEntry base) (a,b) :=
      fun j fit hit => code.2.1 ⟨j,fit,hit.symm⟩
    have data' : PartialFlags.X86_64.Spares (a,b) (PartialFlags.X86_64.observationAt s i.val) := by
      constructor <;> intro p n observed j bound
      · exact data false p n (by simp [flagsAccess, observed]) j bound
      · exact (data true p n (by simp [flagsAccess, observed]) j bound).symm
    refine ⟨_, ?_, PartialFlags.X86_64.stepPeer (w := (a,b)) i related running data'⟩
    rw [← PartialFlags.X86_64.observe_same regs pc i.val]
    exact .flags i ((congrArg Cpu.ms related.1).trans running) (pc.symm ▸ span)
      ((PartialFlags.X86_64.fetchPeer (w := (a,b)) related outside).trans fetched) allowed'
      (fun j => pc.symm ▸ exec j)
  | topic inside allowed exec step =>
    obtain ⟨next, ran, h⟩ := topic_replay step related
      (fun i lt hit => code.2.2 ⟨i, lt, hit.symm⟩) data
    exact ⟨next, .topic inside allowed exec ran, h⟩

end Libp2p.WantsPartial.X86_64
