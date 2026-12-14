import Proofs.MsIsX86_64Setup

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem frameOffset (s : Cpu) (off : Nat) (h : off ≤ 80) :
    (frame s).base + BitVec.ofNat 64 off = s.regs.rsp - BitVec.ofNat 64 (80 - off) := by
  have add : 80 - off + off = 80 := Nat.sub_add_cancel h
  change s.regs.rsp - 80#64 + BitVec.ofNat 64 off = _
  have wordEq : (80#64 : Val) = BitVec.ofNat 64 (80 - off) + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, add]
  rw [wordEq, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem frameWord {s : Cpu} {p : Val} {a : Val} (off : Nat) (fits : off + 8 ≤ 88)
    (location : p = (frame s).base + BitVec.ofNat 64 off)
    (inside : Span p 8 a) : Span (frame s).base (frame s).size a := by
  rw [location] at inside
  exact subspan fits inside

theorem frameWrite {base : Val} {s : Cpu} {r : Region} (e : Entry base s) (fit : r.Valid)
    (listed : r ∈ [recordRegion s, countRegion s, rightRegion s, resultRegion s] ++ codeRegions base)
    (off : Nat) (fits : off + 8 ≤ 80) :
    Disjoint r.base r.size ((frame s).base + BitVec.ofNat 64 off) 8 := by
  intro a read write
  exact e.framePrivate r listed a
    (span_contains (frame_valid e) (frameWord off (by omega) rfl write))
    (span_contains fit read)

theorem jobAddress (s : Cpu) (off : Nat) :
    job s + BitVec.ofNat 64 off = (frame s).base + BitVec.ofNat 64 (24 + off) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, frameOffset s 24 (by decide)]
  rfl

theorem memoryCallAgree {base : Val} {s : Cpu} {r : Region} (e : Entry base s) (fit : r.Valid)
    (listed : r ∈ [recordRegion s, countRegion s, rightRegion s] ++ codeRegions base) :
    Agree (callMemory base s) s.mem r.base r.size := by
  have frameListed :
      r ∈ [recordRegion s, countRegion s, rightRegion s, resultRegion s] ++ codeRegions base := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ⊢ listed
    exact listed.elim (fun inputs => Or.inl
      (inputs.elim Or.inl (fun rest => Or.inr (rest.elim Or.inl (Or.inr ∘ Or.inl)))))
      Or.inr
  let original : Agree s.mem s.mem r.base r.size := fun _ _ => rfl
  have a0 := original.writeWord (word := 0) (resultDisjoint e listed fit)
  have a1 := a0.writeWord (word := 136) (frameWrite e fit frameListed 24 (by decide))
  have a2 := a1.writeWord (word := header s) (frameWrite e fit frameListed 32 (by decide))
  have a3 := a2.writeWord (word := count s) (frameWrite e fit frameListed 40 (by decide))
  have a4 := a3.writeWord (word := 0) (frameWrite e fit frameListed 48 (by decide))
  have a5 := a4.writeWord (word := held s - header s) (frameWrite e fit frameListed 56 (by decide))
  have a6 := a5.writeWord (word := count s) (frameWrite e fit frameListed 64 (by decide))
  have a7 := a6.writeWord (word := resume base) (frameWrite e fit frameListed 16 (by decide))
  dsimp only [callMemory, jobMemory, clearResult]
  have atJob : job s = (frame s).base + 24#64 := by
    simpa only [BitVec.add_zero] using jobAddress s 0
  have atCall : (frame s).base + BitVec.ofNat 64 16 = callStack s := frameOffset s 16 (by decide)
  rw [jobAddress s 8, jobAddress s 16, jobAddress s 24, jobAddress s 32, jobAddress s 40,
    atJob, ← atCall]
  exact a7

theorem returnCall {base : Val} {s : Cpu} :
    (callMemory base s).readSize .q (callStack s) = resume base := by
  exact readSize_writeSize_q _ _ _

theorem lowStackVsReturn (s : Cpu) :
    Disjoint s.regs.rsp 8 (frame s).base 80 := by
  have high : s.regs.rsp = (frame s).base + BitVec.ofNat 64 80 := by
    rw [frameOffset s 80 (by decide)]
    simp
  intro a ra scratch
  exact MplexHeader.partition (base := (frame s).base) (left := 80) (right := 8)
    (by decide) a scratch (high ▸ ra)

theorem slotVsReturn (s : Cpu) (offset : Nat) (fits : offset + 8 ≤ 80) :
    Disjoint s.regs.rsp 8 ((frame s).base + BitVec.ofNat 64 offset) 8 :=
  fun a hi lo => lowStackVsReturn s a hi (subspan fits lo)

theorem callKeepsReturn {base : Val} {s : Cpu} (e : Entry base s) :
    (callMemory base s).readSize .q s.regs.rsp = returnAddress s := by
  have outputApart : Disjoint s.regs.rsp 8 s.regs.rcx 8 := by
    intro a saved output
    have addr : s.regs.rsp = (frame s).base + BitVec.ofNat 64 80 := by
      rw [frameOffset s 80 (by decide)]
      simp
    exact e.framePrivate (resultRegion s) (by simp) a
      (span_contains (frame_valid e) (frameWord 80 (by decide) addr saved))
      (span_contains e.resultValid output)
  have atJob : job s = (frame s).base + 24#64 := (frameOffset s 24 (by decide)).symm
  have atCall : callStack s = (frame s).base + 16#64 := (frameOffset s 16 (by decide)).symm
  dsimp only [callMemory, jobMemory, clearResult]
  rw [jobAddress s 8, jobAddress s 16, jobAddress s 24, jobAddress s 32, jobAddress s 40, atJob, atCall]
  rw [readWord_disjoint _ _ _ _ (slotVsReturn s 16 (by decide)),
    readWord_disjoint _ _ _ _ (slotVsReturn s 64 (by decide)),
    readWord_disjoint _ _ _ _ (slotVsReturn s 56 (by decide)),
    readWord_disjoint _ _ _ _ (slotVsReturn s 48 (by decide)),
    readWord_disjoint _ _ _ _ (slotVsReturn s 40 (by decide)),
    readWord_disjoint _ _ _ _ (slotVsReturn s 32 (by decide)),
    readWord_disjoint _ _ _ _ (slotVsReturn s 24 (by decide)),
    readWord_disjoint _ _ _ _ outputApart]
  rfl

end Libp2p.MsIs.X86_64
