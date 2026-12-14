import Proofs.PeerFindX86_64Saved

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Disjoint)

def restored (r orig : Regs) : Regs :=
  {r with
    rsp := r.rsp + 56
    r15 := orig.r15
    r14 := orig.r14
    r13 := orig.r13
    r12 := orig.r12
    rbp := orig.rbp
    rbx := orig.rbx}

set_option maxHeartbeats 1400000 in
theorem restore (base : Val) (r orig : Regs) (m : Mem) (ret : Val)
    (code : HasImage base m) (saved : Saved r.rsp orig ret m)
    (canReturn : canonical ret = true) :
    Block base (base + 193) r m (restoreEvents base r.rsp) ret (restored r orig) m := by
  have target : canonical (m.readSize .q (r.rsp + 48#64)) = true := saved.link ▸ canReturn
  have b46 := site46 base r m
  have b47 := b46.thenBlock (site47 _ _ _) code
  have b48 := b47.thenBlock (site48 _ _ _) code
  have b49 := b48.thenBlock (site49 _ _ _) code
  have b50 := b49.thenBlock (site50 _ _ _) code
  have b51 := b50.thenBlock (site51 _ _ _) code
  simp only [BitVec.add_assoc] at b51
  have b52 := b51.thenBlock (site52 _ _ _ target) code
  obtain ⟨r15, r14, r13, r12, rbp, rbx, link⟩ := saved
  simp [restoreEvents, restored, BitVec.add_assoc, r14, r13, r12, rbp, rbx, link] at b52 ⊢
  simp at r15
  rw [r15] at b52
  exact b52

def finishRegs (r orig : Regs) : Regs :=
  restored {r with rax := 0, rsp := r.rsp + 104} orig

theorem finish (base ret : Val) (r orig : Regs) (m : Mem)
    (code : HasImage base m) (saved : Saved (r.rsp + 104) orig ret m)
    (outCode : Disjoint base image.length r.r14 8)
    (outStack : Disjoint (r.rsp + 104) 56 r.r14 8) (target : canonical ret = true) :
    Block base (base + 184) r m (finishEvents base r.r14 r.rsp)
      ret (finishRegs r orig) (m.writeSize .q r.r14 r.rax) := by
  have frame := (Changes.refl r.r14 8 m).write 0 (by decide) (a := r.r14)
    (BitVec.add_zero _).symm r.rax
  have after := frame.image outCode code
  have stores := site43 base r m
  have zero := stores.thenBlock (site44 _ _ _) after
  have free := zero.thenBlock (site45 _ _ _) after
  exact free.thenBlock (restore _ _ orig _ _ after
    (saved.agree (frame.agree outStack)) target) after

theorem finish_regs (r orig : Regs) (stack : r.rsp = orig.rsp - 152) :
    let t := finishRegs r orig
    t.rax = 0 ∧ t.rsp = orig.rsp + 8 ∧ t.rbx = orig.rbx ∧ t.rbp = orig.rbp ∧
      t.r12 = orig.r12 ∧ t.r13 = orig.r13 ∧ t.r14 = orig.r14 ∧ t.r15 = orig.r15 := by
  simp [finishRegs, restored, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Libp2p.PeerFind.X86_64
