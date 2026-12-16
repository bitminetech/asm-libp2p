import Proofs.StreamMsProtoX86_64Encoder
namespace Libp2p.StreamMsProto.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
open StreamQueue (Bytes Clear)
open StreamQueue.X86_64 (self weaken keep wordStable byteStable)


theorem middle (e : Boundary r b s q) (h : Encoded b s t q) :
    ∃ u, Segment r b t (middleTrace b s) u ∧ Fixed s u ∧ QueueArgs b s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,mem⟩ := h
  let xs : List (Fin 24) := [13,14,15,16,17,18,19,20,21]
  have im := loaded e (widenLocal (encLocal b s e.valid))
  have im1 := loaded e (widenLocal (stackWord (encLocal b s e.valid) (j:=48) (by decide) 0))
  have im2 := loaded e (widenLocal (hdrStable b s e.valid))
  have im3 := loaded e (widenLocal (packedStable b s e.valid))
  obtain ⟨v0,v1⟩ := recover b s e.valid
  have v2 := (encRead b s e.valid).1
  have ready := headerReady b s e.valid
  have dest := e.queuePC
  simp [slot,ptr,arg,src,header,prepared,packed,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at im im1 im2 im3 v0 v1 v2 ready dest
  have check : Located b t xs ∧ trace t xs = middleTrace b s ∧
      Fixed s (roll t xs) ∧ QueueArgs b s (roll t xs) q := by
    simp [QueueArgs,Fixed,Kept,xs,roll,trace,Located,effect,load,store,callEffect,plus,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      ShellSize.X86_64.trunc_quad,middleTrace,ptr,arg,src,header,prepared,packed,slot,ret,readStored,word,
      sp,pc,live,mem,v0,v1,v2,ready,im,im1,im2,im3,dest]
    exact ⟨kept,ready.2.2.2⟩
  obtain ⟨loc,tr,out⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    have w0 := (e.stack 0 (by decide)).2
    have r0 := (e.stack 5 (by decide)).1
    have r1 := (e.stack 6 (by decide)).1
    have r2 := (e.stack 9 (by decide)).1
    have w1 := (e.stack 7 (by decide)).2
    have w2 := (e.stack 8 (by decide)).2
    have w3 := (e.stack 9 (by decide)).2
    simp [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w0 w1 w2 w3 r0 r1 r2
    simp [middleTrace,permits,slot,BitVec.sub_eq_add_neg,BitVec.add_assoc,r0,r1,r2,w0,w1,w2,w3]
  exact ⟨_,tr ▸ loc.run e.code grant,out⟩

end Libp2p.StreamMsProto.X86_64
