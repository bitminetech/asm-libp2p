import Requirements.NoiseNonceX86_64Equal
import Proofs.NoiseNonceX86_64Concurrency
import Proofs.NoiseNonce

namespace Libp2p.NoiseNonce.X86_64
open X86
open Libp2p.VarintLength.X86_64 (Observation observe Preserved)

private theorem witness {base : Val} {s : Cpu} (entry : Entry base s) :
    ∃ final, Run base s final ∧ final.mem = writeOutput s ∧ final.regs.rax = 0 ∧
    final.regs.rsp = s.regs.rsp + 8 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.ms = none ∧ Preserved final.regs s.regs :=
  execution entry.loaded entry.running entry.pc entry.returnTarget entry.returnSeparate entry.codeSeparate

private theorem cast8 (p : Val) (j : Nat) :
    p + 8 + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (8 + j) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

private theorem outputApart (p : Val) (i j : Nat) (lo : i < 8) (hi : j < 8) :
    p + BitVec.ofNat 64 i ≠ p + 8 + BitVec.ofNat 64 j := by
  intro same
  rw [cast8] at same
  have diff := congrArg (fun x : Val => x - p) same
  change (p + BitVec.ofNat 64 i) - p = (p + BitVec.ofNat 64 (8 + j)) - p at diff
  rw [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.add_comm p, BitVec.add_sub_cancel] at diff
  have nat := congrArg BitVec.toNat diff
  simp only [BitVec.toNat_ofNat] at nat
  omega

private theorem outputMatches {s final : Cpu} (mem : final.mem = writeOutput s)
    (status : final.regs.rax = 0) :
    outcome s final = reference (UInt64.ofBitVec (counter s)) := by
  unfold outcome writeOutput at *
  rw [mem, status, readApart (apart := fun i lo j hi => outputApart _ i j lo hi),
    VarintLength.X86_64.read_write_word, VarintLength.X86_64.read_write_word]
  exact congrArg (fun out => (out, (0 : UInt64))) (words_match_reference (counter s))

private theorem observations (base : Val) (s : Cpu) (event : Observation) (h : event ∈ trace base s) :
    (event.read = none ∨ event.read = some (s.regs.rdi, 8) ∨ event.read = some (s.regs.rsp, 8)) ∧
    (event.write = none ∨ event.write = some (s.regs.rsi, 8) ∨ event.write = some (s.regs.rsi + 8, 8)) := by
  simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem frame {base : Val} {s : Cpu} (entry : Entry base s) (e : Observation)
    (member : e ∈ trace base s) (p : Val) (n : Nat) (written : e.write = some (p,n)) :
    ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
  rcases (observations base s e member).2 with absent | low | high
  · rw [absent] at written; contradiction
  · rw [low, Option.some.injEq, Prod.mk.injEq] at written
    obtain ⟨rfl, rfl⟩ := written
    intro i hi j hj; exact entry.codeSeparate i hi j (by omega)
  · rw [high, Option.some.injEq, Prod.mk.injEq] at written
    obtain ⟨rfl, rfl⟩ := written
    intro i hi j hj; rw [cast8]; exact entry.codeSeparate i hi _ (by omega)

private theorem toReplay {base stop : Val} {s final : Cpu} {events : List Observation}
    (run : Retires base s events final) (ret : final.rip = stop)
    (before : ∀ event ∈ events, event.pc ≠ stop) : Replay base stop s events final := by
  induction run with
  | done => exact .done _ ret
  | @next start _ inst trace running fetched tail ih =>
    have actual : (observe start inst).pc = start.rip := by
      unfold observe
      split <;> rfl
    exact .next running (actual ▸ before _ List.mem_cons_self) fetched (ih ret
      (fun e h => before e (List.mem_cons_of_mem _ h)))

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, run, mem, status, _⟩ := witness entry
    exact ⟨final, run, outputMatches mem status⟩
  · intro base s entry
    obtain ⟨final, run, _, _, sp, ret, status, frame⟩ := witness entry
    exact ⟨final, run, frame, sp, ret, status⟩
  · intro base s entry
    obtain ⟨final, run, mem, _⟩ := witness entry
    refine ⟨final, run, observations base s, ?_⟩
    intro a apart
    rw [mem]
    unfold writeOutput Mem.writeSize
    rw [VarintLength.X86_64.writeN_outside, VarintLength.X86_64.writeN_outside]
    · intro i hi; exact apart i (by change i < 8 at hi; omega)
    · intro i hi; rw [cast8]; exact apart _ (by change i < 8 at hi; omega)
  · intro base s entry
    obtain ⟨final, run, _, _, _, ret, _⟩ := witness entry
    refine ⟨final, run, rfl, toReplay run ret ?_⟩
    intro e member
    simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using (entry.returnOutside 0 (by decide)).symm
    · exact (entry.returnOutside 3 (by decide)).symm
    · exact (entry.returnOutside 6 (by decide)).symm
    · exact (entry.returnOutside 10 (by decide)).symm
    · exact (entry.returnOutside 13 (by decide)).symm
    · exact (entry.returnOutside 17 (by decide)).symm
    · exact (entry.returnOutside 21 (by decide)).symm
    · exact (entry.returnOutside 23 (by decide)).symm
  · intro base s entry
    obtain ⟨final, run, _⟩ := witness entry
    exact ⟨final, run, fun slots size code read write =>
      retires_schedule run entry.loaded slots size code (frame entry) read write⟩
  · intro base s t es et input output stack
    obtain ⟨sf, sr, _⟩ := witness es
    obtain ⟨tf, tr, _⟩ := witness et
    exact ⟨sf, tf, sr, tr, by unfold trace; rw [input, output, stack]⟩
  · intro base s entry
    obtain ⟨final, run, mem, status, _⟩ := witness entry
    exact ⟨final, run, mem, outputMatches mem status⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · intro base s entry
    obtain ⟨final, run, _⟩ := witness entry
    exact ⟨final, run, Retires.ambient run entry.loaded (frame entry)⟩

end Libp2p.NoiseNonce.X86_64
