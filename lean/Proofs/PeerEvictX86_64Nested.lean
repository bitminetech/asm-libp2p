import Proofs.PeerReleaseX86_64Equal
import Proofs.PeerEvictX86_64Dispatch

namespace Libp2p.PeerEvict.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Observation Region Within)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t : Cpu} {q : Request} {i : Nat}

theorem selected_bound (hit : selected q = some i) : i < q.count := by
  have opt := optimal q 0
  rw [← show selected q = winner q 0 from rfl,hit,Best] at opt
  exact opt.2.1


theorem nested (e : Boundary r b s q) (hit : selected q = some i) (a : Args b s t q i) :
    PeerRelease.X86_64.Boundary r (b+192) t q.row ∧ link t = b+105 := by
  have hi := selected_bound hit
  have h : Stable (localBytes s) s.mem t.mem := a.memory.symm ▸ spillStable b s q
  have im : PeerRelease.X86_64.ImageLoaded (b+192) t.mem := by
    unfold PeerRelease.X86_64.ImageLoaded
    rw [← e.leaf]
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (h _ fun ha => (e.separate _ ha).2.1 ⟨j,List.mem_range.mp hj,rfl⟩)
  have ret : t.mem.readSize .q t.regs.rsp = b+105 := by
    rw [a.memory,a.stack,spills,readStored]
  have space := e.space
  have room := e.retSlot
  have align := e.alignedStack
  have fr : (frame s).toNat = s.regs.rsp.toNat - 16 := by
    simp [frame,BitVec.toNat_sub]; omega
  have row := e.rowSpan i hi
  have peerOk := e.peerSpan i hi
  refine ⟨⟨e.valid.1,im,a.pc,a.live,e.execLeaf,e.branches,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,ret⟩
  · have := e.upper
    simp [BitVec.toNat_add]; omega
  · rw [a.row]; exact row.1
  · rw [a.shape]; have := e.requestSpan; omega
  · rw [a.slot]; exact peerOk.1
  · rw [a.stack,fr]; omega
  · rw [a.row]; exact row.2.1
  · rw [a.shape]; exact e.requestAlignment
  · rw [a.slot]; exact peerOk.2.1
  · rw [a.stack,fr]; omega
  · rw [a.shape,← e.fields.1]
    apply h.read
    rintro p ⟨j,hj,eq⟩ hz
    exact (e.separate p hz).2.2.1 ⟨j,by omega,eq⟩
  · rw [a.shape]; simpa using e.header 0 (by decide)
  · rw [a.stack]; exact e.stack.1
  · rw [a.slot]; exact peerOk.2.2
  · rw [a.row]; exact row.2.2
  · rw [ret]; exact e.resumePC
  · rw [ret]
    intro off ho
    have lt : off ≤ 39 := by simp [PeerRelease.X86_64.offsets] at ho; omega
    rw [BitVec.add_assoc]
    intro bad
    have num := congrArg BitVec.toNat bad
    have bb := e.upper
    simp [BitVec.toNat_add] at num
    omega
  · rw [a.row,a.slot]; exact e.distinct i hi i hi
  · intro p owned
    rw [PeerRelease.X86_64.owned,a.row,a.slot] at owned
    obtain ⟨prot,apart⟩ := e.slotApart i hi p owned
    rw [a.shape,a.stack]
    refine ⟨prot.2.1,?_,?_⟩
    · rintro ⟨j,hj,eq⟩; exact prot.2.2.1 ⟨j,by omega,eq⟩
    · rintro ⟨j,hj,eq⟩; exact apart (.inl ⟨j,by omega,eq⟩)

end Libp2p.PeerEvict.X86_64
