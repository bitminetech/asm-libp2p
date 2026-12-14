import Proofs.PeerFindX86_64Segments

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Disjoint)
set_option maxHeartbeats 2400000

def descriptorEvents (base top : Val) : List Observation :=
  [writeEvent (base + 76) 9 (top + 48),
   writeEvent (base + 85) 9 (top + 32),
   writeEvent (base + 94) 9 (top + 40),
   writeEvent (base + 103) 9 (top + 56),
   writeEvent (base + 112) 5 (top + 64),
   writeEvent (base + 117) 5 (top + 72),
   writeEvent (base + 122) 9 (top + 80)]

def descriptorMemory (r : Regs) (m : Mem) : Mem :=
  let m1 := m.writeSize .q (r.rsp + 48) 48
  let m2 := m1.writeSize .q (r.rsp + 32) 48
  let m3 := m2.writeSize .q (r.rsp + 40) 0
  let m4 := m3.writeSize .q (r.rsp + 56) 0
  let m5 := m4.writeSize .q (r.rsp + 64) r.rsi
  let m6 := m5.writeSize .q (r.rsp + 72) r.rcx
  let m7 := m6.writeSize .q (r.rsp + 80) 0
  m7

theorem descriptor (base : Val) (r : Regs) (m : Mem) (code : HasImage base m)
    (apart : Disjoint base image.length (r.rsp + 32) 56) :
    Block base (base + 76) r m (descriptorEvents base r.rsp) (base + 131)
      r (descriptorMemory r m) ∧
    Changes (r.rsp + 32) 56 m (descriptorMemory r m) := by
  have h0 := Changes.refl (r.rsp + 32) 56 m
  have h1 := h0.write 16 (by decide) (a := r.rsp + 48) (by bv_decide) 48
  have h2 := h1.write 0 (by decide) (a := r.rsp + 32) (by bv_decide) 48
  have h3 := h2.write 8 (by decide) (a := r.rsp + 40) (by bv_decide) 0
  have h4 := h3.write 24 (by decide) (a := r.rsp + 56) (by bv_decide) 0
  have h5 := h4.write 32 (by decide) (a := r.rsp + 64) (by bv_decide) r.rsi
  have h6 := h5.write 40 (by decide) (a := r.rsp + 72) (by bv_decide) r.rcx
  have h7 := h6.write 48 (by decide) (a := r.rsp + 80) (by bv_decide) 0
  refine ⟨?_, h7⟩
  have b22 := site22 base r m
  have b23 := b22.thenBlock (site23 _ _ _) (h1.image apart code)
  have b24 := b23.thenBlock (site24 _ _ _) (h2.image apart code)
  have b25 := b24.thenBlock (site25 _ _ _) (h3.image apart code)
  have b26 := b25.thenBlock (site26 _ _ _) (h4.image apart code)
  have b27 := b26.thenBlock (site27 _ _ _) (h5.image apart code)
  have b28 := b27.thenBlock (site28 _ _ _) (h6.image apart code)
  exact b28

end Libp2p.PeerFind.X86_64
