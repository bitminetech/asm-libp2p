import Proofs.PeerFindX86_64Public

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open ByteEquality.X86_64 (Fits Access access)
open Discv5.Baseline (Region)
open MplexHeader (Span)
variable {s : Cpu} {base p q : Val} {size n extent table : Nat} {id : PeerID} {es : List Entry}

theorem location {off : Nat} (valid : Region.Valid ⟨p,size⟩)
    (pos : q = p + BitVec.ofNat 64 off) (inside : off < size) :
    q.toNat = p.toNat + off := by
  change p.toNat + size ≤ 2^64 at valid
  rw [pos,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem subFits {a : Access} (valid : Region.Valid ⟨p,size⟩) (off : Nat)
    (pos : q = p + BitVec.ofNat 64 off) (room : off + n ≤ size)
    (fit : Fits ⟨q,n⟩ a) : Fits ⟨p,size⟩ a := by
  intro i hi
  obtain ⟨inRange,lo,upper⟩ := fit i hi
  change q.toNat ≤ a.2.1.toNat + i at lo
  change a.2.1.toNat + i < q.toNat + n at upper
  have eq := location valid pos (by omega)
  exact ⟨inRange, by change p.toNat ≤ _; omega, by change _ < p.toNat + size; omega⟩

theorem fitsAt {write : Bool} (valid : Region.Valid ⟨p,size⟩) (off : Nat)
    (pos : q = p + BitVec.ofNat 64 off) (room : off + n ≤ size) :
    Fits ⟨p,size⟩ (write,q,n) := by
  intro i hi
  change i < n at hi
  have eq := location valid pos (by omega)
  change p.toNat + size ≤ 2^64 at valid
  change q.toNat + i < 2^64 ∧ p.toNat ≤ q.toNat + i ∧ q.toNat + i < p.toNat + size
  omega

theorem Boundary.stackValid (h : Boundary base s extent table id es) :
    Region.Valid ⟨bottom s,184⟩ := by
  have hi := h.stackEnd
  have room := h.stackRoom
  have pos : bottom s = s.regs.rsp - 176 := by
    unfold bottom innerStack frame
    simp only [BitVec.sub_sub]
    rfl
  change (bottom s).toNat + 184 ≤ 2^64
  rw [pos, BitVec.toNat_sub_of_le room]
  change s.regs.rsp.toNat - 176 + 184 ≤ 2^64
  omega

theorem Boundary.stackWrite (h : Boundary base s extent table id es) :
    Region.Valid ⟨bottom s,176⟩ := by
  have fit : (bottom s).toNat + 184 ≤ 2^64 := h.stackValid
  change (bottom s).toNat + 176 ≤ 2^64
  omega

theorem Boundary.stateValid (h : Boundary base s extent table id es) :
    Region.Valid ⟨s.regs.rdi,extent⟩ := Nat.le_of_lt h.layout.endFits

theorem Boundary.stackAccess (h : Boundary base s extent table id es) {w : Bool}
    (off : Nat) (pos : q = bottom s + BitVec.ofNat 64 off) (room : off + n ≤ 176) :
    InBounds s extent (w,q,n) := by
  cases w
  · exact Or.inl (fitsAt h.stackValid off pos (by omega))
  · exact Or.inl (fitsAt h.stackWrite off pos room)

theorem Boundary.stackPart (h : Boundary base s extent table id es) {a : Access}
    (off : Nat) (pos : q = bottom s + BitVec.ofNat 64 off) (room : off + n ≤ 176)
    (fit : Fits ⟨q,n⟩ a) : InBounds s extent a := by
  unfold InBounds
  split
  · exact Or.inl (subFits h.stackWrite off pos room fit)
  · exact Or.inl (subFits h.stackValid off pos (by omega) fit)

theorem Boundary.stateAccess (h : Boundary base s extent table id es)
    (off : Nat) (pos : q = s.regs.rdi + BitVec.ofNat 64 off) (room : off + n ≤ extent) :
    InBounds s extent (false,q,n) :=
  Or.inr (Or.inl (fitsAt h.stateValid off pos room))

theorem Outside.inputs {t : Cpu} (frame : Outside s t)
    (h : Boundary base s extent table id es) (a : Val)
    (loan : Span s.regs.rdi extent a ∨ Span s.regs.rsi 48 a ∨ Span s.regs.rdx 8 a) :
    t.mem.read a = s.mem.read a := by
  apply frame a
  · rintro ⟨i,hi,pos⟩
    have stack : Span (bottom s) 184 a := ⟨i,by omega,pos⟩
    rcases loan with node | query | size
    · exact h.stackState a node stack
    · exact h.stackQuery a query stack
    · exact h.stackLength a size stack
  · rcases loan with node | query | size
    · exact h.outputState a node
    · exact h.outputQuery a query
    · exact h.outputLength a size

end Libp2p.PeerFind.X86_64
