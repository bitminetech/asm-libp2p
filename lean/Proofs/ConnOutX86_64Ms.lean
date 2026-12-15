import Proofs.ConnOutX86_64Setup
import Proofs.MsPutX86_64Equal

namespace Libp2p.ConnOut.X86_64
open X86 hiding Region
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem msBoundary (e : Boundary r b s q) (a : MsArgs b s t) :
    MsPut.X86_64.Boundary r (b-1648) t q.message := by
  have h : Stable (stackByte s) s.mem t.mem := a.memory.symm ▸ savedStable b s
  have ret : t.mem.readSize .q t.regs.rsp = b+24 := by
    rw [a.memory,a.stack,saved,readStored]
  obtain ⟨span,al,space,fa⟩ := bounds e
  have lo := e.lower
  constructor
  · exact e.valid.1
  · unfold MsPut.X86_64.ImageLoaded
    rw [← e.ms]
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (h _ fun ha => (e.separate _ (.inl ha)).2.1 ⟨j,List.mem_range.mp hj,rfl⟩)
  · exact a.pc
  · exact a.live
  · exact e.encoder
  · exact e.branches
  · change (b-1648#64).toNat + 84 ≤ 2^64
    simp [BitVec.toNat_sub]; omega
  · rw [a.source];exact e.sourceSpan
  · rw [a.slice];exact e.sliceSpan
  · rw [a.buffer];simp [BitVec.toNat_add];omega
  · rw [a.stack];omega
  · rw [a.source];exact e.sourceAlign
  · rw [a.slice];exact e.sliceAlign
  · rw [a.buffer];simp [BitVec.toNat_add];omega
  · rw [a.stack];exact al
  · rw [a.slice,← e.data.1]
    apply h.read
    exact fun _ ⟨j,hj,eq⟩ hz => (e.separate _ (.inl hz)).2.2.2.1 ⟨j,by omega,eq⟩
  · rw [a.slice,← e.data.2.1]
    apply h.read
    exact fun _ x hz => (e.separate _ (.inl hz)).2.2.2.1
      (asRegion.mp (subrange 8 (by decide) (asRegion.mpr x)))
  · intro i hi
    rw [a.source]
    exact (h _ (fun hz => (e.separate _ (.inl hz)).2.2.2.2.1
      (asRegion.mp (sourceWithin _ hi)))).trans (e.data.2.2.1 i hi)
  · rw [a.slice];exact e.header.1
  · rw [a.slice];exact e.header.2
  · rw [a.source];exact e.body
  · rw [a.stack];exact (slotRW e).1
  · rw [a.buffer];exact (stackRW e 16 (by decide)).2
  · rw [a.buffer];exact fun p hp => (byteRW e p (.inl (stageByte s hp))).2
  · rw [ret];exact canon e 24 (by decide)
  · rw [ret]
    intro i hi bad
    have bound : i ≤ 83 := by simp [MsPut.X86_64.offsets] at hi; omega
    have wrong : BitVec.ofNat 64 i = 1672#64 := by bv_omega
    have den := congrArg BitVec.toNat wrong
    simp at den;omega
  · rw [a.buffer,a.source,a.slice,a.stack]
    intro p hp
    have st := stageByte s hp
    have prot := e.separate p (.inl st)
    exact ⟨prot.2.1,prot.2.2.2.2.1,prot.2.2.2.1,slotAway s
      (asRegion.mp (subrange 16 (by decide) (asRegion.mpr hp)))⟩

theorem msUnique {v : Cpu} (entry : MsPut.X86_64.Boundary r (b-1648) t q.message)
    (left : MsPut.X86_64.Run r (b-1648) t u q.message)
    (right : MsPut.X86_64.Run r (b-1648) t v q.message) : u = v := by
  have term : MsPut.X86_64.TerminationClaim := MsPut.X86_64.equal.termination
  obtain ⟨_,_,_,unique,_⟩ := term _ _ _ _ entry
  exact (unique _ _ left).1.trans (unique _ _ right).1.symm

theorem msResult (a : MsArgs b s t) (entry : MsPut.X86_64.Boundary r (b-1648) t q.message) :
    ∃ u, MsPut.X86_64.Run r (b-1648) t u q.message ∧ Framed b s u q := by
  have ref : MsPut.X86_64.ReferenceClaim := MsPut.X86_64.equal.reference
  have abi : MsPut.X86_64.ABIClaim := MsPut.X86_64.equal.abi
  obtain ⟨u,run,_,mem,_⟩ := ref _ _ _ _ entry
  obtain ⟨v,run',live,pc,stack,regs⟩ := abi _ _ _ _ entry
  cases msUnique entry run run'
  refine ⟨u,run,⟨⟨live,?_,?_⟩,?_,?_⟩⟩
  · rw [stack,a.stack,slot];bv_omega
  · have h := a.regs
    simp only [Kept,MsPut.X86_64.Preserved] at regs h ⊢
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
    obtain ⟨a1,a2,a3,a4,a5,a6,_,a7,a8,a9,a10,a11⟩ := regs
    exact ⟨a1.trans h1,a2.trans h2,a3.trans h3,a4.trans h4,a5.trans h5,a6.trans h6,
      a7.trans h7,a8.trans h8,a9.trans h9,a10.trans h10,a11.trans h11⟩
  · rw [pc,a.memory,a.stack,saved,readStored]
  · rw [mem,MsPut.X86_64.expected,a.buffer,a.memory]; rfl

end Libp2p.ConnOut.X86_64
