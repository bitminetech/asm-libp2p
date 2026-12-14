import Proofs.PeerFindX86_64Bounds

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open ByteEquality.X86_64 (access Fits)
open ByteComparison.X86_64 (InBounds)
variable {s : Cpu} {base : Val} {extent table : Nat} {id : PeerID} {es : List Entry}
  {x y off : Nat} {log : List Observation}

theorem InnerTrace.confined (h : Boundary base s extent table id es)
    (room : off + 72 ≤ extent)
    (trace : InnerTrace base (frame s) (startSlot s off + 24) s.regs.rsi x y log) :
    Confined s extent log := by
  obtain ⟨u,info,rfl⟩ := trace
  obtain ⟨_,_,bounded,_⟩ := ByteComparison.X86_64.equal.memorySafety _ _ info.entry
  intro event he a ha
  have limits := bounded event he a ha
  unfold ByteComparison.X86_64.InBounds at limits
  rcases limits with slot | rest
  · unfold ByteComparison.X86_64.frameArea ByteComparison.X86_64.callSlot at slot
    rw [info.stack] at slot
    exact h.stackPart 0 (q := bottom s) (BitVec.add_zero _).symm (by decide : 0 + 8 ≤ 176) slot
  split at rest
  · unfold ByteEquality.X86_64.resultRegion at rest
    rw [info.output] at rest
    exact h.stackPart 104 (q := resultPtr (frame s)) (by
      unfold bottom resultPtr innerStack
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl) (by decide : 104 + 8 ≤ 176) rest
  · rename_i read
    rcases rest with job | left | right | ret
    · unfold ByteComparison.X86_64.jobArea at job
      rw [info.job] at job
      exact h.stackPart 56 (q := jobPtr (frame s)) (by
        unfold bottom jobPtr innerStack
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        rfl) (by decide : 56 + 48 ≤ 176) job
    · unfold ByteEquality.X86_64.leftRegion at left
      rw [info.lhs,info.data] at left
      unfold Libp2p.PeerFind.X86_64.InBounds
      rw [if_neg read]
      refine Or.inr (Or.inl (subFits h.stateValid (off + 24)
        (q := startSlot s off + 24) (n := 48) ?_ (by omega) left))
      rw [startSlot,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    · unfold ByteEquality.X86_64.rightRegion at right
      rw [info.rhs,info.data] at right
      unfold Libp2p.PeerFind.X86_64.InBounds
      rw [if_neg read]
      exact Or.inr (Or.inr (Or.inl right))
    · unfold ByteComparison.X86_64.returnArea at ret
      rw [info.stack] at ret
      exact h.stackPart 16 (q := frame s - 8) (BitVec.sub_add_cancel _ _).symm
        (by decide : 16 + 8 ≤ 176) ret

theorem Confined.append {xs ys : List Observation} (a : Confined s extent xs)
    (b : Confined s extent ys) : Confined s extent (xs ++ ys) := by
  intro e he
  exact (List.mem_append.mp he).elim (a e) (b e)

end Libp2p.PeerFind.X86_64
