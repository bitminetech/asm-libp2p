import Proofs.PeerFindX86_64Stage
import Models.PeerFindX86_64Lookup

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open ByteEquality.X86_64 (descriptor snapshot)
open ByteComparison.X86_64 (rightLength)
variable {sp row base left right : Val} {x y : Nat} {m n : Mem} {s t : Cpu}
  {id : PeerID} {e : Entry} {es : List Entry}

theorem Identifier.keep (a : Identifier sp left id m)
    (frame : Changes (innerStack sp) 128 m n) : Identifier sp left id n :=
  ⟨a.layout, (frame.snapshot a.layout.apart).trans a.data⟩

theorem Record.keep (a : Record sp row e m) (frame : Changes (innerStack sp) 128 m n) :
    Record sp row e n := by
  refine ⟨?_, ?_, a.flagApart, a.lengthApart⟩
  · have w : n.readSize .d (row + 4) = m.readSize .d (row + 4) :=
      Mem.readN_congr _ _ _ 4 (fun i hi => frame.agree a.flagApart _ ⟨i, hi, rfl⟩)
    exact w.trans a.occupies
  · intro used
    obtain ⟨len, ident⟩ := a.identifier used
    exact ⟨(frame.word a.lengthApart).trans len, ident.keep frame⟩

theorem Records.keep (rows : Records sp row m es) (frame : Changes (innerStack sp) 128 m n) :
    Records sp row n es := by
  induction es generalizing row with
  | nil => trivial
  | cons e es ih =>
    rw [Records] at rows ⊢
    exact ⟨rows.1.keep frame, ih rows.2⟩

private theorem zero_flag (w : BitVec 32) :
    (w.zeroExtend 64 &&& 4294967295#64 = 0#64) ↔ w = 0#32 := by
  constructor
  · intro eq
    apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth] at h
    change (w.toNat % 2^64) &&& (2^32 - 1) = 0 at h
    have small := w.isLt
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show w.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt small] at h
    exact h
  · intro eq; subst w; rfl

theorem Record.vacant {r : Regs} (a : Record sp r.r12 e m) :
    occupiedWord r m = 0 ↔ e.occupancy = 0#32 := by
  unfold occupiedWord
  rw [a.occupies]
  exact zero_flag _

theorem InnerTrace.unique {u v : List Observation}
    (first : InnerTrace base sp left right x y u)
    (second : InnerTrace base sp left right x y v) : u = v := by
  obtain ⟨s,a,rfl⟩ := first
  obtain ⟨t,b,rfl⟩ := second
  exact ByteComparison.X86_64.equal.publicTrace _ _ _ a.entry b.entry
    ⟨a.data.trans b.data.symm, a.other.trans b.other.symm, a.job.trans b.job.symm,
      a.lhs.trans b.lhs.symm, a.rhs.trans b.rhs.symm, a.output.trans b.output.symm,
      a.stack.trans b.stack.symm⟩

theorem InnerTrace.bound {u : List Observation}
    (trace : InnerTrace base sp left right id.length y u) : u.length ≤ 469 := by
  obtain ⟨s,a,rfl⟩ := trace
  have len := ByteComparison.X86_64.trace_count a.entry
  rw [a.data] at len
  change _ ≤ 37 + 9 * (idLength id).toNat at len
  rw [lengthNat] at len
  have hi := id.lengthFits
  unfold idExtent at hi
  omega

end Libp2p.PeerFind.X86_64
