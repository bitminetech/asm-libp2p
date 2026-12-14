import Proofs.FanoutClearTopicX86_64Footprint
import Proofs.WantsPartialX86_64Locality
import Proofs.PeerTopicAtX86_64Concurrency

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (RelatedPatch may_readN writeN_commute)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

macro "wrapper_local " decl:ident : term => do
  let pre := Lean.Name.num `_private.Proofs.WantsPartialX86_64Locality 0
  pure (Lean.mkIdent (pre ++ `Libp2p.WantsPartial.X86_64 ++ decl.getId))

macro "mplex_local " decl:ident : term => do
  let pre := Lean.Name.num `_private.Proofs.MplexHeaderX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.MplexHeader.X86_64 ++ decl.getId))

macro "leaf_local" : term => do
  let pre := Lean.Name.num `_private.Proofs.PeerTopicAtX86_64Concurrency 0
  pure (Lean.mkIdent (pre ++ `Libp2p.PeerTopicAt.X86_64.step_replay))

def EventSafe (e : Event) (a : Val) : Prop :=
  ∀ w p n, (w,p,n) ∈ e.2 → ∀ i < n, p + BitVec.ofNat 64 i ≠ a

def CodeSafe (base a : Val) : Prop :=
  ¬ Span base 123 a ∧ ¬ Span (leaf base) 32 a

private theorem patchedRead {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (ptr : Val)
    (safe : ∀ j < 8, ptr + BitVec.ofNat 64 j ≠ a) :
    t.mem.readSize .q ptr = s.mem.readSize .q ptr := by
  apply may_readN
  intro j hi
  rw [rel.2, Mem.read_write_ne _ _ _ _ (safe j hi)]

private theorem pushPatch {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (live : s.ms = none) (r : GPR) (width : Nat)
    (safe : ∀ j < 8, s.regs.rsp - 8#64 + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step ⟨.push .q (.reg r),width⟩ s) (step ⟨.push .q (.reg r),width⟩ t) a b := by
  let m := t.mem
  rw [rel.1, pushEffect s live, pushEffect ({s with mem := m} : Cpu) live]
  exact ⟨rfl, writeN_commute rel.2 _ _ 8 (fun j hi eq => safe j hi eq.symm)⟩

private theorem popPatch {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (live : s.ms = none) (r : GPR) (width : Nat)
    (safe : ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step ⟨.pop .q (.reg r),width⟩ s) (step ⟨.pop .q (.reg r),width⟩ t) a b := by
  let m := t.mem
  have same := patchedRead rel s.regs.rsp safe
  rw [rel.1, popEffect s live, popEffect ({s with mem := m} : Cpu) live]
  refine ⟨?_, rel.2⟩
  simp only [popState]
  change _ = { ((s.setReg .q .rsp (s.regs.rsp + 8#64)).setReg .q r
    (s.mem.readSize .q s.regs.rsp)).setRip (s.rip + BitVec.ofNat 64 width) with mem := m }
  rw [show m.readSize .q s.regs.rsp = _ from same]
  rfl

private theorem cmpPatch {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (live : s.ms = none)
    (safe : ∀ j < 8, s.regs.rbx + 1336#64 + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step instructions[10]! s) (step instructions[10]! t) a b := by
  let m := t.mem
  have same := patchedRead rel (s.regs.rbx + 1336#64) safe
  rw [rel.1]
  change RelatedPatch (step ⟨.bin .cmp .q (.reg .r12) (memory .rbx 1336), 7⟩ s)
    (step ⟨.bin .cmp .q (.reg .r12) (memory .rbx 1336), 7⟩ {s with mem := m}) a b
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Regs.get, Cpu.setRip, Cpu.setFlags, memory, Ea.addr, Ea.offset, wellFormed2, Operand.isMem, (show ((1336 : Int) : Val) = 1336#64 from rfl), same]
  refine ⟨?_, rel.2⟩
  rw [show m.readSize .q (s.regs.rbx + 1336#64) = s.mem.readSize .q (s.regs.rbx + 1336#64) from same]

macro "observed_address" : tactic => `(tactic|
  first | exact List.mem_cons_self | (simp [observation, instructions, sites, memory,
    YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get] <;> rfl))

macro "memory_free " relation:ident running:ident : tactic => `(tactic|
  (rw [($relation).1];
   simp [instructions, sites, step, Cpu.stopped, Op.lockIllegal, (show _ from $running), wellFormed2,
     Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
     Cpu.setFlags, Flags.shiftCount, Regs.get, Cpu.setRipChecked, Cpu.halt, Ea.addr, Ea.offset, Scale.toVal];
   repeat first | (solve | exact ⟨rfl, ($relation).2⟩) | split))

private theorem instructionPatch {s t : Cpu} {a : Val} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (live : s.ms = none) (i : Fin 37)
    (safe : EventSafe (observation s instructions[i.val]!) a) :
    RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! t) a b := by
  obtain ⟨i, bound⟩ := i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
    i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
    i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨
    i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pushPatch rel live .rbx 1 (safe true _ 8 List.mem_cons_self)
  · exact pushPatch rel live .rbp 1 (safe true _ 8 List.mem_cons_self)
  · exact pushPatch rel live .r12 2 (safe true _ 8 List.mem_cons_self)
  · exact pushPatch rel live .r13 2 (safe true _ 8 List.mem_cons_self)
  · exact (mplex_local peer_neutral) rel live .rsp false 24
  · memory_free rel live
  · exact (wrapper_local peer_load) rel live .r13 .rsi 0 3 (safe false _ 8 (by observed_address))
  · exact (wrapper_local peer_load) rel live .rbp .rsi 8 4 (safe false _ 8 (by observed_address))
  · memory_free rel live
  · memory_free rel live
  · exact cmpPatch rel live (safe false _ 8 (by observed_address))
  · memory_free rel live
  · apply (mplex_local peer_spill) rel live .r12 0 4
    intro j ok eq
    exact safe true _ 8 (by observed_address) j ok eq.symm
  · apply (mplex_local peer_spill) rel live .r13 8 5
    intro j ok eq
    exact safe true _ 8 (by observed_address) j ok eq.symm
  · memory_free rel live
  · memory_free rel live
  · memory_free rel live
  · apply (mplex_local peer_call) rel live (-19132)
    intro j ok eq
    exact safe true _ 8 List.mem_cons_self j ok eq.symm
  · exact (wrapper_local peer_load) rel live .rax .rsp 16 5 (safe false _ 8 (by observed_address))
  · memory_free rel live
  · exact (wrapper_local peer_load) rel live .rcx .rax 0 3 (safe false _ 8 (by observed_address))
  · memory_free rel live
  · memory_free rel live
  · memory_free rel live
  · apply (wrapper_local peer_store) rel live {base := some .rax} rfl s.regs.rcx (.reg .rcx) 3
      (by intro m; simp [Cpu.readOperand, Cpu.getReg, Regs.get]) rfl
    exact safe true _ 8 (by observed_address)
  · exact (wrapper_local peer_load) rel live .rcx .rbp 296 7 (safe false _ 8 (by observed_address))
  · exact (mplex_local peer_neutral) rel live .rcx false 1
  · apply (wrapper_local peer_store) rel live {base := some .rbp, disp := 296}
      rfl s.regs.rcx (.reg .rcx) 7 (by intro m; simp [Cpu.readOperand, Cpu.getReg, Regs.get]) rfl
    exact safe true _ 8 (by observed_address)
  · memory_free rel live
  · memory_free rel live
  · memory_free rel live
  · exact (mplex_local peer_neutral) rel live .rsp true 24
  · exact popPatch rel live .r13 2 (safe false _ 8 List.mem_cons_self)
  · exact popPatch rel live .r12 2 (safe false _ 8 List.mem_cons_self)
  · exact popPatch rel live .rbp 1 (safe false _ 8 List.mem_cons_self)
  · exact popPatch rel live .rbx 1 (safe false _ 8 List.mem_cons_self)
  · exact (mplex_local peer_return) rel live (safe false _ 8 List.mem_cons_self)

private theorem fetchPatch {base a : Val} {s t : Cpu} {b : BitVec 8}
    (rel : RelatedPatch s t a b) (outside : ¬ Span base 123 a) : fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip rel.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [rel.2, Mem.read_write_ne _ _ _ _ (fun hit => outside ⟨i, List.mem_range.mp member, hit.symm⟩)]
  unfold fetch
  rw [pc, bytes]

private theorem observationMemory (s : Cpu) (m : Mem) (inst : Instr) :
    observation {s with mem := m} inst = observation s inst := by
  cases inst with
  | mk op width => cases op <;> rfl

theorem Step.patch {base : Val} {s t patched : Cpu} {event : Event}
    {a : Val} {b : BitVec 8} (current : Step base s t event)
    (rel : RelatedPatch s patched a b) (code : CodeSafe base a) (data : EventSafe event a) :
    ∃ next, Step base patched next event ∧ RelatedPatch t next a b := by
  cases current with
  | wrapper i live pc fetched =>
    have running : patched.ms = none := (congrArg Cpu.ms rel.1).trans live
    have samePC := congrArg Cpu.rip rel.1
    have fetched' := (fetchPatch rel code.1).trans fetched
    have observed : observation patched instructions[i.val]! = observation s instructions[i.val]! := by
      rw [rel.1, observationMemory]
    refine ⟨step instructions[i.val]! patched, ?_, instructionPatch rel live i data⟩
    rw [← observed]
    exact .wrapper i running (samePC.trans pc) fetched'
  | peerTopic inside step =>
    obtain ⟨next, ran, same⟩ := leaf_local step rel
      (fun i lt hit => code.2 ⟨i, lt, hit.symm⟩) data
    exact ⟨next, .peerTopic inside ran, same⟩

end Libp2p.FanoutClearTopic.X86_64
