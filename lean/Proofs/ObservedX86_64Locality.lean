import Proofs.ObservedX86_64
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.Observed.X86_64

open X86
open Libp2p.VarintLength.X86_64
  (ReadEq RelatedPatch StateEq applyStateWrites may_readN writeN_commute
    return_mem_change applyStateWrites_append)

def Outside (base : Val) (size : Nat) (peer : Val) : Prop :=
  ∀ i < size, base + BitVec.ofNat 64 i ≠ peer

def Peer (base : Val) (entry : Cpu) (address : Val) : Prop :=
  Outside base image.length address ∧
  Outside entry.regs.rdi 32 address ∧ Outside entry.regs.rsi 8 address ∧
  Outside entry.regs.rsp 8 address ∧ Outside entry.regs.rdx 32 address

def AccessApart (s : Cpu) (inst : Instr) (peer : Val) : Prop :=
  ∀ access ∈ accesses s inst, Outside access.address access.width peer

private theorem scope_apart {entry : Cpu} {base peer : Val}
    (outside : Peer base entry peer) {s : Cpu} {inst : Instr}
    (scope : ∀ a ∈ accesses s inst, Scope entry a) :
    AccessApart s inst peer := by
  intro access member i hi
  have inside := scope access member
  have away (p : Val) (n : Nat)
      (outside : Outside p n peer) (within : access.At p n) :
      access.address + BitVec.ofNat 64 i ≠ peer := by
    obtain ⟨off, fit, addr⟩ := within
    have within : off + i < n := by omega
    simpa only [addr, BitVec.ofNat_add, BitVec.add_assoc] using outside (off + i) within
  cases h : access.write
  · rcases (show access.At entry.regs.rdi 32 ∨ access.At entry.regs.rsi 8 ∨ access.At entry.regs.rsp 8
      from by simpa [Scope, h] using inside) with input | selector | stack
    · exact away _ _ outside.2.1 input
    · exact away _ _ outside.2.2.1 selector
    · exact away _ _ outside.2.2.2.1 stack
  · exact away _ _ outside.2.2.2.2 (by simpa [Scope, h] using inside)

private theorem read_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (address : Val)
    (apart : Outside address 8 a) :
    m.readSize .q address = s.mem.readSize .q address := by
  apply may_readN
  intro i inside
  rw [memory, Mem.read_write_ne _ _ _ _ (apart i inside)]

set_option linter.unusedSimpArgs false in
private theorem load_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (dst : GPR) (addr : Ea) (len : Nat) (unlocked : addr.lock = false) (unsegmented : addr.seg = none)
    (apart : Outside (addr.addr s (s.rip + BitVec.ofNat 64 len)) 8 a) :
    RelatedPatch (step ⟨.mov .q (.reg dst) (.mem addr), len⟩ s)
      (step ⟨.mov .q (.reg dst) (.mem addr), len⟩ {s with mem := m}) a b := by
  have value := read_peer memory _ apart
  simp [Ea.addr, Ea.offset, Cpu.getReg, unsegmented] at value
  simp [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, unlocked, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setRip,
    Cpu.setReg, Ea.addr, Ea.offset, Cpu.getReg, unsegmented, value, RelatedPatch, memory]

set_option linter.unusedSimpArgs false in

private theorem store_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (size : Size) (dst : Ea) (src : Operand) (len : Nat)
    (unlocked : dst.lock = false) (notMem : src.isMem = false)
    (apart : Outside (dst.addr s (s.rip + BitVec.ofNat 64 len)) size.bytes a) :
    RelatedPatch (step ⟨.mov size (.mem dst) src, len⟩ s)
      (step ⟨.mov size (.mem dst) src, len⟩ {s with mem := m}) a b := by
  cases src with
  | mem => simp [Operand.isMem] at notMem
  | reg r high8 =>
    simp [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, unlocked, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.getReg,
      RelatedPatch, Mem.writeSize, Ea.addr, Ea.offset, Cpu.getReg]
    exact writeN_commute memory _ _ _ (fun i hi => (apart i hi).symm)
  | imm n =>
    simp [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, unlocked, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      RelatedPatch, Mem.writeSize, Ea.addr, Ea.offset, Cpu.getReg]
    exact writeN_commute memory _ _ _ (fun i hi => (apart i hi).symm)

private theorem return_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (apart : Outside s.regs.rsp 8 a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := m}) a b := by
  rw [return_mem_change s m running (read_peer memory _ apart)]
  have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
theorem step_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (inst : Instr) (leaf : inst ∈ instructions) (apart : AccessApart s inst a) :
    RelatedPatch (step inst s) (step inst t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    solve
    | refine load_peer memory running _ _ _ rfl rfl ?_
      exact apart ⟨false, _, 8⟩ (by simp [accesses, Ea.addr, Ea.offset])
    | refine store_peer memory running _ _ _ _ rfl rfl ?_
      exact apart ⟨true, _, _⟩ (by simp [accesses, Ea.addr, Ea.offset])
    | refine return_peer memory running ?_
      exact apart ⟨false, s.regs.rsp, 8⟩ (by simp [accesses, Ea.addr, Ea.offset])
  all_goals
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch]
    first
    | exact memory
    | split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and]
  all_goals split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and]

#print axioms step_peer

private theorem access_mem (s : Cpu) (m : Mem) (inst : Instr) :
    accesses {s with mem := m} inst = accesses s inst := by
  unfold accesses
  split <;> rfl

set_option maxRecDepth 4000 in
private theorem image_peer {base a : Val} {s t : Cpu} {b : BitVec 8}
    (related : RelatedPatch s t a b) (loaded : ImageLoaded base s.mem)
    (code : Outside base image.length a) : ImageLoaded base t.mem := by
  unfold ImageLoaded at loaded ⊢
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  rw [related.2, Mem.read_write_ne _ _ _ _ (code i (List.mem_range.mp member))]

theorem FetchTrace.patch {base a : Val} {entry initial final patched : Cpu} {sites : List Nat}
    (trace : FetchTrace base (Scope entry) sites initial final) (b : BitVec 8)
    (outside : Peer base entry a) (related : RelatedPatch initial patched a b) :
    ∃ result, FetchTrace base (Scope entry) sites patched result ∧ RelatedPatch final result a b := by
  induction trace generalizing patched with
  | done => exact ⟨patched, .done _, related⟩
  | @next i rest s serial within running pc loaded footprint tail ih =>
    have inInstructions : i < instructions.length := within
    have leaf : instructions[i]! ∈ instructions := by
      rw [getElem!_pos instructions i inInstructions]
      exact List.getElem_mem _
    have apart : AccessApart s instructions[i]! a := scope_apart outside footprint
    have after := step_peer related running _ leaf apart
    obtain ⟨result, nextTrace, finalRelated⟩ := ih after
    refine ⟨result, .next within ?_ ?_ (image_peer related loaded outside.1) ?_ nextTrace, finalRelated⟩
    · exact (congrArg Cpu.ms related.1).trans running
    · exact (congrArg Cpu.rip related.1).trans pc
    · intro a member
      rw [related.1, access_mem] at member
      exact footprint a member

abbrev Writes := List (Val × BitVec 8)

theorem FetchTrace.patches {base : Val} {entry initial final : Cpu} {sites : List Nat}
    (trace : FetchTrace base (Scope entry) sites initial final)
    (writes : Writes) (outside : ∀ w ∈ writes, Peer base entry w.1) :
    ∃ result, FetchTrace base (Scope entry) sites (applyStateWrites initial writes) result ∧
      StateEq (applyStateWrites final writes) result := by
  induction writes generalizing initial final with
  | nil => exact ⟨final, trace, VarintLength.X86_64.StateEq.refl _⟩
  | cons w rest ih =>
    obtain ⟨after, newTrace, observed⟩ := trace.patch w.2 (outside w (by simp))
      (patched := {initial with mem := initial.mem.write w.1 w.2}) ⟨rfl, fun _ => rfl⟩
    obtain ⟨result, scheduled, related⟩ := ih newTrace (fun z hz => outside z (by simp [hz]))
    have same : StateEq {final with mem := final.mem.write w.1 w.2} after := observed
    exact ⟨result, scheduled,
      VarintLength.X86_64.StateEq.trans (VarintLength.X86_64.StateEq.writes same rest) related⟩

private theorem writes_preserve {α : Type} (observe : Cpu → α)
    (one : ∀ s a b, observe {s with mem := s.mem.write a b} = observe s)
    (s : Cpu) (writes : Writes) : observe (applyStateWrites s writes) = observe s := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact (ih _).trans (one s w.1 w.2)

private theorem writes_rip (s : Cpu) (writes : Writes) :
    (applyStateWrites s writes).rip = s.rip :=
  writes_preserve Cpu.rip (by intros; rfl) s writes

private theorem writes_read (s : Cpu) (writes : Writes) (address : Val)
    (apart : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.read address = s.mem.read address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    exact (ih {s with mem := s.mem.write w.1 w.2}
      (fun v hv => apart v (by simp [hv]))).trans
      (Mem.read_write_ne _ _ _ _ (apart w (by simp)))

private theorem readBytes_agree (m n : Mem) (p : Val) (size : Nat)
    (agrees : ∀ i < size, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    readBytes m p size = readBytes n p size := by
  induction size generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold readBytes
    congr 1
    · simpa using agrees 0 (by omega)
    · apply ih
      intro i bound
      simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1] using agrees (1 + i) (by omega)

/-- Each peer slot takes effect before its fetched instruction. Return ends the schedule. -/
inductive Interleaves (base stop : Val) : List Nat → List Writes → Cpu → Cpu → Prop
  | done (s : Cpu) (returned : s.rip = stop) : Interleaves base stop [] [] s s
  | next {i : Nat} {sites : List Nat} {slots : List Writes} {initial after final : Cpu}
      (writes : Writes) (pending : initial.rip ≠ stop)
      (cpu : StepFrom base (applyStateWrites initial writes) after)
      (rest : Interleaves base stop sites slots after final) :
      Interleaves base stop (i :: sites) (writes :: slots) initial final

theorem FetchTrace.schedule {base stop : Val} {entry initial final : Cpu} {sites : List Nat}
    (trace : FetchTrace base (Scope entry) sites initial final)
    (returned : final.rip = stop)
    (outsideReturn : ∀ i (hi : i < offsets.length), base + BitVec.ofNat 64 offsets[i] ≠ stop)
    (slots : List Writes) (count : slots.length = sites.length)
    (allowed : ∀ w ∈ slots.flatten, Peer base entry w.1) :
    ∃ result, Interleaves base stop sites slots initial result ∧
      StateEq (applyStateWrites final slots.flatten) result := by
  induction sites generalizing initial final slots with
  | nil =>
    cases trace
    cases slots with
    | nil => exact ⟨_, .done _ returned, VarintLength.X86_64.StateEq.refl _⟩
    | cons => simp at count
  | cons i is ih =>
    cases slots with
    | nil => simp at count
    | cons front tail =>
      have frontAllowed : ∀ w ∈ front, Peer base entry w.1 :=
        fun w member => allowed w (by simp [member])
      have tailAllowed : ∀ w ∈ tail.flatten, Peer base entry w.1 :=
        fun w member => allowed w (by simp [member])
      obtain ⟨patchedFinal, patched, peerOrder⟩ := trace.patches front frontAllowed
      cases patched with
      | next within running pc loaded footprint remaining =>
        have beforeReturn : initial.rip ≠ stop := by
          rw [← writes_rip initial front, pc]
          exact outsideReturn i within
        have step : StepFrom base (applyStateWrites initial front)
            (step instructions[i]! (applyStateWrites initial front)) := by
          refine ⟨running, instructions[i]!, ?_, rfl⟩
          simpa only [getElem!_pos instructions i (show i < instructions.length from within)] using
            fetch_site base _ i within loaded pc
        have stillReturned : patchedFinal.rip = stop :=
          (congrArg Cpu.rip peerOrder.1).trans ((writes_rip final front).trans returned)
        obtain ⟨result, following, same⟩ := ih remaining stillReturned tail (by simpa using count) tailAllowed
        refine ⟨result, .next front beforeReturn step following, ?_⟩
        simpa only [List.flatten_cons, applyStateWrites_append] using
          VarintLength.X86_64.StateEq.trans (VarintLength.X86_64.StateEq.writes peerOrder tail.flatten) same

theorem scheduled_baseline (base : Val) (s : Cpu) (entry : s.rip = base)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none) (apart : CodeSeparate base s.regs.rdx)
    (can : ∀ i : Val, i ∈ ([67, 82, 95, 106, 139] : List Val) → canonical (s.rip + i) = true)
    (returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (stack : ∀ i < 8, ∀ j < 32, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j)
    (separate : ∀ i (hi : i < offsets.length),
      base + BitVec.ofNat 64 offsets[i] ≠ s.mem.readSize .q s.regs.rsp)
    (slots : List Writes) (count : slots.length = (path (ipv6 s) (quic s)).length)
    (allowed : ∀ w ∈ slots.flatten, Peer base s w.1) :
    ∃ serial final,
      FetchTrace base (Scope s) (path (ipv6 s) (quic s)) s serial ∧
      Interleaves base (s.mem.readSize .q s.regs.rsp) (path (ipv6 s) (quic s)) slots s final ∧
      StateEq (applyStateWrites serial slots.flatten) final ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rax = 0 ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧
      savedRegs final.regs = savedRegs s.regs ∧
      (readBytes final.mem s.regs.rdx 32).map BitVec.toNat = referenceOutput s := by
  have trace := fetched_path base s entry loaded running apart can
  obtain ⟨pc, status, sp, mem, active, saved⟩ := decoded_return s running can returnCanonical stack
  obtain ⟨final, schedule, related⟩ := trace.schedule pc separate slots count allowed
  refine ⟨_, final, trace, schedule, related, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Cpu.rip related.1).trans ((writes_rip ..).trans pc)
  · exact (congrArg (fun c : Cpu => c.regs.rax) related.1).trans
      ((writes_preserve (fun c => c.regs.rax) (by intros; rfl) ..).trans status)
  · exact (congrArg (fun c : Cpu => c.regs.rsp) related.1).trans
      ((writes_preserve (fun c => c.regs.rsp) (by intros; rfl) ..).trans sp)
  · exact (congrArg Cpu.ms related.1).trans
      ((writes_preserve Cpu.ms (by intros; rfl) ..).trans active)
  · exact (congrArg (fun c : Cpu => savedRegs c.regs) related.1).trans
      ((writes_preserve (fun c => savedRegs c.regs) (by intros; rfl) ..).trans saved)
  · rw [← body_bytes s]
    apply congrArg (List.map BitVec.toNat)
    apply readBytes_agree
    intro i hi
    exact (related.2 _).trans ((writes_read _ slots.flatten _ (fun w member =>
      (allowed w member).2.2.2.2 i hi)).trans (congrArg (fun m : Mem => m.read _) mem))

#print axioms scheduled_baseline

end Libp2p.Observed.X86_64
