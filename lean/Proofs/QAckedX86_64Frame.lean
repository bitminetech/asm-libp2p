import Proofs.QAckedX86_64Update

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Peer.X86_64 (testRax)

variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

omit placement in
theorem hit_memory (base : Val) (s : Cpu) (q : QStreamOf.Lookup) (hit : q.result ≠ 0) :
    referenceMemory base s q = (lookupMemory base s q).writeSize .q (flight s q)
      (remainingWord (s.mem.readSize .q (flight s q)) (count s)) := by
  simp [referenceMemory, changedWord, hit, lookupMemory, flight]

omit placement in
theorem miss_memory (base : Val) (s : Cpu) (q : QStreamOf.Lookup) (miss : q.result = 0) :
    referenceMemory base s q = lookupMemory base s q := by
  simp [referenceMemory, changedWord, miss, lookupMemory]

omit placement in
theorem reference_agree {base : Val} {s : Cpu} {q : QStreamOf.Lookup} {p : Val} {n : Nat}
    (stack : Disjoint p n (frame s) 120)
    (data : q.result ≠ 0 → Disjoint p n (flight s q) 8) :
    Agree (referenceMemory base s q) s.mem p n := by
  by_cases miss : q.result = 0
  · rw [miss_memory base s q miss]
    exact lookup_agree base s q stack
  · rw [hit_memory base s q miss]
    exact Agree.writeWord (lookup_agree base s q stack) (data miss)

theorem reference_loaded {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    HasImage base (referenceMemory base s q) := by
  unfold HasImage memoryImage
  refine Eq.trans ?_ e.wrapper
  apply List.map_congr_left
  intro i hi
  rw [reference_agree e.wrapperFrame _ _ ⟨i, List.mem_range.mp hi, rfl⟩]
  intro hit a code data
  exact e.stateWrapper a (subspan (flight_fits q hit).1 data) code

structure RestoreInput (base : Val) (s u : Cpu) (q : QStreamOf.Lookup) : Prop where
  pc : u.rip = site base 25
  sp : u.regs.rsp = frame s + 8#64
  mem : u.mem = referenceMemory base s q
  live : u.ms = none
  ambient : VarintLength.X86_64.ambient u = VarintLength.X86_64.ambient s
  oracle : u.oracle.bits = s.oracle.bits

theorem update_post {base : Val} {s t : Cpu} {q : QStreamOf.Lookup}
    (h : UpdateInput base s t q) :
    RestoreInput base s (updateBody base s t q) q := by
  by_cases miss : q.result = 0
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [updateBody, updatedEntry, testRax, miss, Cpu.setRip, Cpu.setFlags,
      Cpu.setReg, Cpu.undefBit, h.rsp, h.live, h.ambient, h.oracle, h.mem, miss_memory, Regs.set]
    exact h.ambient
  · have live : (loadedCount base s t q).ms = none := h.live
    unfold updateBody
    rw [if_neg miss, subtracted_effect _ live, selected_effect _ live, compared_effect _ live]
    refine ⟨rfl, h.rsp, ?_, h.live, h.ambient, h.oracle⟩
    change t.mem.writeSize .q (flight s q) _ = referenceMemory base s q
    rw [h.mem, hit_memory base s q miss]

theorem update_steps {base : Val} {s t : Cpu} {q : QStreamOf.Lookup}
    (e : Entry base s q) (h : UpdateInput base s t q) :
    Retires base
      ([(site base 15, [(false, slot s 6, 8)]), (site base 16, []), (site base 17, [])] ++
       (if q.result = 0 then [] else [
        (site base 18, []), (site base 19, [(false, flight s q, 8)]),
        (site base 20, [(false, ack s + 8#64, 8)]), (site base 21, []),
        (site base 22, []), (site base 23, []), (site base 24, [(true, flight s q, 8)])]))
      t (updateBody base s t q) := by
  by_cases miss : q.result = 0
  · simpa [miss, updateBody] using reaches_update e h
  · simp only [if_neg miss]
    exact (reaches_update e h).append (present_steps e h miss)

end Libp2p.QAcked.X86_64
