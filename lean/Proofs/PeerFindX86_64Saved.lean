import Proofs.PeerFindX86_64Spill

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

theorem slot_separation (p : Val) {i j : Nat} (hi : i ≤ 184) (hj : j ≤ 184)
    (sep : i + 8 ≤ j ∨ j + 8 ≤ i) :
    Disjoint (p + BitVec.ofNat 64 i) 8 (p + BitVec.ofNat 64 j) 8 := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have same : p + BitVec.ofNat 64 (i + x) = p + BitVec.ofNat 64 (j + y) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp same)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i + x < 2^64 by omega),
    Nat.mod_eq_of_lt (show j + y < 2^64 by omega)] at eq
  omega

structure Saved (p : Val) (r : Regs) (ret : Val) (m : Mem) : Prop where
  r15 : m.readSize .q (p + 0#64) = r.r15
  r14 : m.readSize .q (p + 8#64) = r.r14
  r13 : m.readSize .q (p + 16#64) = r.r13
  r12 : m.readSize .q (p + 24#64) = r.r12
  rbp : m.readSize .q (p + 32#64) = r.rbp
  rbx : m.readSize .q (p + 40#64) = r.rbx
  link : m.readSize .q (p + 48#64) = ret

theorem Saved.agree {m n : Mem} {p ret : Val} {r : Regs}
    (saved : Saved p r ret m) (keep : Agree n m p 56) : Saved p r ret n := by
  have word (i : Nat) (fit : i + 8 ≤ 56) :
      n.readSize .q (p + BitVec.ofNat 64 i) = m.readSize .q (p + BitVec.ofNat 64 i) :=
    Agree.readWord (fun a ha => keep a (MplexHeader.subspan fit ha))
  exact ⟨(word 0 (by decide)).trans saved.r15,
    (word 8 (by decide)).trans saved.r14,
    (word 16 (by decide)).trans saved.r13,
    (word 24 (by decide)).trans saved.r12,
    (word 32 (by decide)).trans saved.rbp,
    (word 40 (by decide)).trans saved.rbx,
    (word 48 (by decide)).trans saved.link⟩

theorem spill_saved (r : Regs) (m : Mem) :
    Saved (r.rsp - 48) r (m.readSize .q r.rsp) (spillMemory r m) := by
  let p := r.rsp - 48
  have link : m.readSize .q (p + 48#64) = m.readSize .q r.rsp := by
    rw [show p + 48#64 = r.rsp from BitVec.sub_add_cancel _ _]
  have rewriteSpill : spillMemory r m =
      let m1 := m.writeSize .q (p + 40#64) r.rbx
      let m2 := m1.writeSize .q (p + 32#64) r.rbp
      let m3 := m2.writeSize .q (p + 24#64) r.r12
      let m4 := m3.writeSize .q (p + 16#64) r.r13
      let m5 := m4.writeSize .q (p + 8#64) r.r14
      let m6 := m5.writeSize .q (p + 0#64) r.r15
      m6 := by
    unfold spillMemory
    simp only [p, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [rewriteSpill]
  change Saved p _ _ _
  have away (m : Mem) (v : Val) (i j : Nat) (hi : i ≤ 48) (lt : j + 8 ≤ i) :
      (m.writeSize .q (p + BitVec.ofNat 64 j) v).readSize .q (p + BitVec.ofNat 64 i) =
        m.readSize .q (p + BitVec.ofNat 64 i) :=
    readWord_disjoint _ _ _ _ (slot_separation p (by omega) (by omega) (.inr lt))
  constructor
  · exact readSize_writeSize_q _ _ _
  · rw [away _ _ 8 0 (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · rw [away _ _ 16 0 (by decide) (by decide),
        away _ _ 16 8 (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · rw [away _ _ 24 0 (by decide) (by decide),
        away _ _ 24 8 (by decide) (by decide),
        away _ _ 24 16 (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · rw [away _ _ 32 0 (by decide) (by decide),
        away _ _ 32 8 (by decide) (by decide),
        away _ _ 32 16 (by decide) (by decide),
        away _ _ 32 24 (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · rw [away _ _ 40 0 (by decide) (by decide),
        away _ _ 40 8 (by decide) (by decide),
        away _ _ 40 16 (by decide) (by decide),
        away _ _ 40 24 (by decide) (by decide),
        away _ _ 40 32 (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · rw [away _ _ 48 0 (by decide) (by decide),
        away _ _ 48 8 (by decide) (by decide),
        away _ _ 48 16 (by decide) (by decide),
        away _ _ 48 24 (by decide) (by decide),
        away _ _ 48 32 (by decide) (by decide),
        away _ _ 48 40 (by decide) (by decide)]
    exact link

end Libp2p.PeerFind.X86_64
