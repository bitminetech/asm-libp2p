import Proofs.PeerFindX86_64InnerBounds

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open ByteEquality.X86_64 (access)
variable {s : Cpu} {base : Val} {extent table : Nat} {id : PeerID} {es : List Entry}
  {off : Nat} {e : Entry} {log : List Observation}

theorem Confined.cons {o : Observation} :
    Confined s extent (o :: log) ↔
      (∀ a ∈ access o, InBounds s extent a) ∧ Confined s extent log := by
  simp [Confined]

theorem Confined.nil : Confined s extent [] := by simp [Confined]

local macro "accesses" : tactic => `(tactic|
  simp [Confined.cons, Confined.nil, access, readEvent, writeEvent, pcEvent])

theorem prologue_confined (h : Boundary base s extent table id es) :
    Confined s extent (spillEvents base s.regs.rsp ++ headerEvents base s.regs.rdx s.regs.rdi) := by
  unfold spillEvents headerEvents
  accesses
  refine ⟨h.stackAccess 168 ?_ (by decide),
    h.stackAccess 160 ?_ (by decide),
    h.stackAccess 152 ?_ (by decide),
    h.stackAccess 144 ?_ (by decide),
    h.stackAccess 136 ?_ (by decide),
    h.stackAccess 128 ?_ (by decide),
    Or.inr (Or.inr (Or.inr (fitsAt h.lengthFit 0 (BitVec.add_zero _).symm (by decide)))),
    h.stateAccess 1328 rfl (by have := h.headerFit; omega),
    h.stateAccess 1336 rfl h.headerFit⟩
  all_goals unfold bottom innerStack frame
  all_goals simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

theorem epilogue_confined (h : Boundary base s extent table id es) :
    Confined s extent (finishEvents base s.regs.rcx (frame s)) := by
  unfold finishEvents restoreEvents
  accesses
  refine ⟨Or.inr (fitsAt h.outputFit 0 (BitVec.add_zero _).symm (by decide)),
    h.stackAccess 128 ?_ (by decide),
    h.stackAccess 136 ?_ (by decide),
    h.stackAccess 144 ?_ (by decide),
    h.stackAccess 152 ?_ (by decide),
    h.stackAccess 160 ?_ (by decide),
    h.stackAccess 168 ?_ (by decide),
    Or.inl (fitsAt h.stackValid 176 ?_ (by decide))⟩
  all_goals unfold bottom innerStack frame
  all_goals simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

theorem prepare_confined (h : Boundary base s extent table id es) (room : off + 72 ≤ extent) :
    Confined s extent (stageEvents base (frame s) (startSlot s off)) := by
  unfold stageEvents prepareEvents descriptorEvents invokeEvents
  accesses
  refine ⟨h.stateAccess (off+16) (by rw [startSlot,BitVec.ofNat_add,BitVec.add_assoc]) (by omega),
    h.stackAccess 72 ?_ (by decide),
    h.stackAccess 56 ?_ (by decide),
    h.stackAccess 64 ?_ (by decide),
    h.stackAccess 80 ?_ (by decide),
    h.stackAccess 88 ?_ (by decide),
    h.stackAccess 96 ?_ (by decide),
    h.stackAccess 104 ?_ (by decide),
    h.stackAccess 16 ?_ (by decide)⟩
  all_goals unfold bottom innerStack frame
  all_goals simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

theorem inspect_confined (h : Boundary base s extent table id es) (room : off + 72 ≤ extent) :
    Confined s extent (inspectEvents base (startSlot s off)) := by
  unfold inspectEvents
  accesses
  exact h.stateAccess (off+4) (by rw [startSlot,BitVec.ofNat_add,BitVec.add_assoc]) (by omega)

theorem decision_confined (h : Boundary base s extent table id es) :
    Confined s extent (decideEvents base (frame s)) := by
  unfold decideEvents
  accesses
  exact h.stackAccess 104 (by
    unfold bottom innerStack
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl) (by decide)

theorem Attempt.confined (h : Boundary base s extent table id es) (room : off + 72 ≤ extent)
    (visit : Attempt base (frame s) (startSlot s off) s.regs.rsi id e log) :
    Confined s extent log := by
  unfold Attempt at visit
  split at visit
  · rw [visit]; exact inspect_confined h room
  · obtain ⟨inner,trace,rfl⟩ := visit
    exact ((inspect_confined h room).append ((prepare_confined h room).append
      (trace.confined h room))).append (decision_confined h)

theorem LoopTrace.confined {entries : List Entry} (h : Boundary base s extent table id es)
    (fit : off + entries.length * stride ≤ extent)
    (trace : LoopTrace base (frame s) s.regs.rsi id (startSlot s off) entries log) :
    Confined s extent log := by
  induction entries generalizing off log with
  | nil => rw [LoopTrace] at trace; rw [trace]; unfold noMatch; accesses
  | cons e entries ih =>
    rw [LoopTrace] at trace
    obtain ⟨a,visit,rest⟩ := trace
    simp only [List.length_cons,stride,Nat.add_mul] at fit
    have seen := visit.confined h (by omega)
    split at rest
    · rw [rest]
      exact seen.append (by unfold foundEvents; accesses)
    · obtain ⟨tail,next,rfl⟩ := rest
      have pos : startSlot s off + 184 = startSlot s (off + 184) := by
        rw [startSlot,startSlot,BitVec.ofNat_add,BitVec.add_assoc]
        rfl
      rw [pos] at next
      exact (seen.append (by unfold advanceEvents; accesses)).append
        (ih (by unfold stride; omega) next)

theorem Trace.confined (h : Boundary base s extent table id es) (trace : Trace base s table id es log) :
    Confined s extent log := by
  obtain ⟨body,b,rfl⟩ := trace
  exact ((prologue_confined h).append (b.confined h h.layout.tableFits)).append (epilogue_confined h)

#print axioms Trace.confined

end Libp2p.PeerFind.X86_64
