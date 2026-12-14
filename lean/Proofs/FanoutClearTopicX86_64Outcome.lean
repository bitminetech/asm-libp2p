import Proofs.FanoutClearTopicX86_64Return

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem writeWordsRespect {m m' : Mem} (same : VarintLength.X86_64.ReadEq m m')
    (ws : List (Val × Val)) :
    VarintLength.X86_64.ReadEq (writeWords m ws) (writeWords m' ws) := by
  induction ws generalizing m m' with
  | nil => exact same
  | cons w tail ih => exact ih (sameWord same w.1 w.2)

theorem writesAgreeOn {m m' : Mem} {a : Val} (same : m.read a = m'.read a)
    (ws : List (Val × Val)) :
    (writeWords m ws).read a = (writeWords m' ws).read a := by
  induction ws generalizing m m' with
  | nil => exact same
  | cons w tail ih =>
    apply ih
    by_cases hit : Span w.1 8 a
    · exact writeNOn w.2 8 hit
    · have outside : ∀ i < 8, a ≠ w.1 + BitVec.ofNat 64 i := fun i fit eq => hit ⟨i,fit,eq⟩
      exact (VarintLength.X86_64.writeN_outside m w.1 a w.2 8 outside).trans
        (same.trans (VarintLength.X86_64.writeN_outside m' w.1 a w.2 8 outside).symm)

theorem finalMemoryOutside {base : Val} {s t : Cpu} (h : Header base s t (input s).peers) :
    ∀ a, ¬ Span (frame s) 72 a →
      t.mem.read a = (writeWords s.mem (stateWrites s (input s).peers)).read a := by
  intro a outside
  have disjoint : Disjoint a 1 (frame s) 72 := by
    rintro x ⟨i,hi,rfl⟩ touched
    have zero : i = 0 := by omega
    apply outside
    simpa [zero] using touched
  have here : Span a 1 a := ⟨0,by decide, by simp⟩
  exact (h.memory a).trans ((activeFrame base s _ disjoint a here).trans
    (writesAgreeOn (savedFrame s disjoint a here) (stateWrites s (input s).peers)))

theorem completeExecution {base : Val} {s : Cpu} (e : Entry base s) :
    ∃ u, Retires base (fullTrace base s) s u ∧
      u.rip = returnPC s ∧ u.ms = none ∧ u.regs.rax = status ∧
      u.regs.rsp = s.regs.rsp + 8#64 ∧ u.regs.rbx = s.regs.rbx ∧ u.regs.rbp = s.regs.rbp ∧
      u.regs.r12 = s.regs.r12 ∧ u.regs.r13 = s.regs.r13 ∧
      u.mem.readSize .q (input s).countAddress = 0 ∧
      ∀ a, ¬ Span (frame s) 72 a →
        u.mem.read a = (writeWords s.mem (stateWrites s (input s).peers)).read a := by
  obtain ⟨pre, start⟩ := startScan e
  obtain ⟨t, scan, h⟩ := scanPrefix e start (input s).peers (Nat.le_refl _)
  obtain ⟨u, finish, pc, live, status, rsp, rbx, rbp, r12, r13, mem⟩ := returnFromScan e h
  have count := countAtStep e.geometry
    (saveR13 s).mem (savedFrame s (fun a state frame => e.frameState a frame state)) h.bound
  have apart : Disjoint (input s).state (input s).bytes (frame s) 72 :=
    fun a state frame => e.frameState a frame state
  have countAgree := Agree.readWord (Agree.subspan
    (show Agree t.mem _ (input s).state (input s).bytes from
      Agree.trans (fun a _ => h.memory a) (activeFrame base s _ apart)) (countFits e.geometry))
  have finalCount : u.mem.readSize .q (input s).countAddress = 0 := by
    rw [mem]
    exact countAgree.trans (count.trans (congrArg (BitVec.ofNat 64) (remainingDone (input s))))
  exact ⟨u, pre.append (scan.append finish), pc, live, status, rsp, rbx, rbp, r12, r13,
    finalCount, mem ▸ finalMemoryOutside h⟩

end Libp2p.FanoutClearTopic.X86_64
