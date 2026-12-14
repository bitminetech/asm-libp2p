import Proofs.PeerFindX86_64Segments

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Disjoint)
set_option maxHeartbeats 2400000

def spillEvents (base top : Val) : List Observation :=
  [writeEvent base 1 (top - 8),
   writeEvent (base + 1) 1 (top - 16),
   writeEvent (base + 2) 2 (top - 24),
   writeEvent (base + 4) 2 (top - 32),
   writeEvent (base + 6) 2 (top - 40),
   writeEvent (base + 8) 2 (top - 48)]

def spillMemory (r : Regs) (m : Mem) : Mem :=
  let m1 := m.writeSize .q (r.rsp - 8) r.rbx
  let m2 := m1.writeSize .q (r.rsp - 16) r.rbp
  let m3 := m2.writeSize .q (r.rsp - 24) r.r12
  let m4 := m3.writeSize .q (r.rsp - 32) r.r13
  let m5 := m4.writeSize .q (r.rsp - 40) r.r14
  let m6 := m5.writeSize .q (r.rsp - 48) r.r15
  m6

theorem spill (base : Val) (r : Regs) (m : Mem) (code : HasImage base m)
    (apart : Disjoint base image.length (r.rsp - 48) 48) :
    Block base (base + 0) r m (spillEvents base r.rsp) (base + 10)
      {r with rsp := r.rsp - 48} (spillMemory r m) ∧
    Changes (r.rsp - 48) 48 m (spillMemory r m) := by
  have h0 := Changes.refl (r.rsp - 48) 48 m
  have h1 := h0.write 40 (by decide) (a := r.rsp - 8) (by bv_decide) r.rbx
  have h2 := h1.write 32 (by decide) (a := r.rsp - 16) (by bv_decide) r.rbp
  have h3 := h2.write 24 (by decide) (a := r.rsp - 24) (by bv_decide) r.r12
  have h4 := h3.write 16 (by decide) (a := r.rsp - 32) (by bv_decide) r.r13
  have h5 := h4.write 8 (by decide) (a := r.rsp - 40) (by bv_decide) r.r14
  have h6 := h5.write 0 (by decide) (a := r.rsp - 48) (by bv_decide) r.r15
  refine ⟨?_, h6⟩
  have b0 := site0 base r m
  have b1 := b0.thenBlock (site1 _ _ _) (h1.image apart code)
  simp only [BitVec.sub_sub] at b1
  have b2 := b1.thenBlock (site2 _ _ _) (h2.image apart code)
  simp only [BitVec.sub_sub] at b2
  have b3 := b2.thenBlock (site3 _ _ _) (h3.image apart code)
  simp only [BitVec.sub_sub] at b3
  have b4 := b3.thenBlock (site4 _ _ _) (h4.image apart code)
  simp only [BitVec.sub_sub] at b4
  have b5 := b4.thenBlock (site5 _ _ _) (h5.image apart code)
  simp only [BitVec.sub_sub] at b5
  exact b5

end Libp2p.PeerFind.X86_64
