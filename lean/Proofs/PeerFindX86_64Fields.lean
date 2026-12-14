import Proofs.PeerFindX86_64Descriptor
import Proofs.PeerFindX86_64Saved

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Disjoint)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open ByteEquality.X86_64 (Descriptor)

structure Fields (p left right : Val) (m : Mem) : Prop where
  leftExtent : m.readSize .q (p + 0#64) = 48
  leftOffset : m.readSize .q (p + 8#64) = 0
  rightExtent : m.readSize .q (p + 16#64) = 48
  rightOffset : m.readSize .q (p + 24#64) = 0
  count : m.readSize .q (p + 32#64) = left
  other : m.readSize .q (p + 40#64) = right

theorem Fields.keep {p left right : Val} {m n : Mem}
    (data : Fields p left right m) (keep : Agree n m p 48) : Fields p left right n := by
  have word (i : Nat) (fit : i + 8 ≤ 48) :
      n.readSize .q (p + BitVec.ofNat 64 i) = m.readSize .q (p + BitVec.ofNat 64 i) :=
    Agree.readWord (fun a ha => keep a (MplexHeader.subspan fit ha))
  exact ⟨(word 0 (by decide)).trans data.leftExtent,
    (word 8 (by decide)).trans data.leftOffset,
    (word 16 (by decide)).trans data.rightExtent,
    (word 24 (by decide)).trans data.rightOffset,
    (word 32 (by decide)).trans data.count,
    (word 40 (by decide)).trans data.other⟩

theorem Fields.job {s : Cpu} {left right : Val}
    (data : Fields s.regs.rdi left right s.mem) :
    ByteEquality.X86_64.descriptor s = (⟨48,0,48,0,left⟩ : Descriptor) ∧
    ByteComparison.X86_64.rightLength s = right := by
  obtain ⟨a,b,c,d,e,f⟩ := data
  rw [BitVec.add_zero] at a
  have mk {w x y z l : Val} (hw : w = 48) (hx : x = 0) (hy : y = 48)
      (hz : z = 0) (hl : l = left) :
      (⟨w,x,y,z,l⟩ : Descriptor) = ⟨48,0,48,0,left⟩ := by rw [hw,hx,hy,hz,hl]
  exact ⟨mk a b c d e, f⟩

theorem descriptor_fields (r : Regs) (m : Mem) :
    Fields (r.rsp + 32) r.rsi r.rcx (descriptorMemory r m) := by
  have away (m : Mem) (v : Val) (i j : Nat) (hi : i ≤ 80) (hj : j ≤ 80)
      (sep : i + 8 ≤ j ∨ j + 8 ≤ i) :
      (m.writeSize .q (r.rsp + BitVec.ofNat 64 j) v).readSize .q (r.rsp + BitVec.ofNat 64 i) =
        m.readSize .q (r.rsp + BitVec.ofNat 64 i) :=
    readWord_disjoint _ _ _ _ (slot_separation r.rsp (by omega) (by omega) sep)
  unfold descriptorMemory
  constructor
  all_goals simp only [BitVec.add_assoc]
  · erw [away _ _ 32 80 (by decide) (by decide) (by decide),
        away _ _ 32 72 (by decide) (by decide) (by decide),
        away _ _ 32 64 (by decide) (by decide) (by decide),
        away _ _ 32 56 (by decide) (by decide) (by decide),
        away _ _ 32 40 (by decide) (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · erw [away _ _ 40 80 (by decide) (by decide) (by decide),
        away _ _ 40 72 (by decide) (by decide) (by decide),
        away _ _ 40 64 (by decide) (by decide) (by decide),
        away _ _ 40 56 (by decide) (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · erw [away _ _ 48 80 (by decide) (by decide) (by decide),
        away _ _ 48 72 (by decide) (by decide) (by decide),
        away _ _ 48 64 (by decide) (by decide) (by decide),
        away _ _ 48 56 (by decide) (by decide) (by decide),
        away _ _ 48 40 (by decide) (by decide) (by decide),
        away _ _ 48 32 (by decide) (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · erw [away _ _ 56 80 (by decide) (by decide) (by decide),
        away _ _ 56 72 (by decide) (by decide) (by decide),
        away _ _ 56 64 (by decide) (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · erw [away _ _ 64 80 (by decide) (by decide) (by decide),
        away _ _ 64 72 (by decide) (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _
  · erw [away _ _ 72 80 (by decide) (by decide) (by decide)]
    exact readSize_writeSize_q _ _ _

def invokeRegs (r : Regs) : Regs :=
  {r with rsi := r.rdi, rdi := r.rsp + 32, rcx := r.rsp + 80}

theorem invoke (base : Val) (r : Regs) (m : Mem) (code : HasImage base m) :
    Block base (base + 131) r m (invokeEvents base) (base + 144) (invokeRegs r) m := by
  have b29 := site29 base r m
  have b30 := b29.thenBlock (site30 _ _ _) code
  have b31 := b30.thenBlock (site31 _ _ _) code
  exact b31

end Libp2p.PeerFind.X86_64
