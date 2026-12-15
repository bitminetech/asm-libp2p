import Proofs.ConnOutARM64Ms
import Proofs.NoiseOutARM64Equal

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request}

structure NoiseFields (t : State) (q : Request) : Prop where
  lengths : NoiseOut.ARM64.lengths t = q.lengths
  mode : NoiseOut.ARM64.transport t = q.transport
  wanted : (NoiseOut.ARM64.wanted t).toNat = q.message.total

theorem fields (e : CallBoundary b s q) (a : NoiseArgs b s t q) : NoiseFields t q := by
  have same (i : Nat) (hi : i+8 ≤ 1680) :
      t.mem.read64 (address (s.readReg64 .x0) i) = s.mem.read64 (address (s.readReg64 .x0) i) := by
    rw [a.memory]
    exact (stagedStable e.valid s).read64 (fun j hj h =>
      e.privateStack _ h (subrange i hi ⟨⟨j,hj⟩,rfl⟩))
  obtain ⟨_,_,_,used,raw,flags⟩ := e.data
  have hu : q.used ≤ 768 := e.valid.2.usedWithin
  have hr : q.raw ≤ q.used := e.valid.2.rawWithin
  constructor
  · unfold NoiseOut.ARM64.lengths NoiseOut.ARM64.used NoiseOut.ARM64.raw
    rw [a.conn]
    have u := (same 152 (by decide)).trans used
    have r := (same 1624 (by decide)).trans raw
    change t.mem.read64 (_+152) = _ at u
    change t.mem.read64 (_+1624) = _ at r
    rw [u,r,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : q.used < 2^64),Nat.mod_eq_of_lt (by omega : q.raw < 2^64)]
    rfl
  · unfold NoiseOut.ARM64.transport NoiseOut.ARM64.flags
    rw [a.conn]
    have f : t.mem.read64 (s.readReg64 .x0+8) = _ := same 8 (by decide)
    rw [f]; exact flags
  · have limit := (size e.valid).2
    have word : (stage s q).read64 (frame s+32) = BitVec.ofNat 64 q.message.total :=
      (staged (laws _) e.valid (saved s)).1
    rw [NoiseOut.ARM64.wanted,a.size,a.memory,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem noiseBoundary (e : CallBoundary b s q) (a : NoiseArgs b s t q) :
    NoiseOut.ARM64.Entry (b-14656) t := by
  have h : Stable (stackByte s) s.mem t.mem := a.memory.symm ▸ stagedStable e.valid s
  have resume := loaded e h (fun _ => Or.inl) ⟨10,by decide⟩
  have lo := e.lower
  have span := frameBound e
  have al := frameAlignment e
  constructor
  · exact NoiseOutImage e.noise (fun j => h.2.2.2 _ fun ha => (e.separate _ (.inl ha)).2.2.1 ⟨j,rfl⟩)
  · exact a.live
  · exact a.pc
  · rw [(fields e a).lengths]; exact e.valid.2
  · simp [BitVec.toNat_sub]; omega
  · rw [a.conn]; exact e.connSpan
  · rw [a.size]; simp [BitVec.toNat_add]; omega
  · rw [a.output]; simp [BitVec.toNat_add]; omega
  · rw [a.conn]; exact e.connAlign
  · rw [a.size]; simp [BitVec.toNat_add]; omega
  · rw [a.output]; simp [BitVec.toNat_add]; omega
  · rw [a.conn]; exact h.2.1 _ _ (connRW e 152 (by decide)).1
  · rw [a.size]; exact h.2.1 _ _ (stackRW e 32 (by decide)).1
  · rw [a.conn]; exact h.2.1 _ _ (connRW e 8 (by decide)).1
  · rw [a.conn,h.2.2.1]; exact (connRW e 152 (by decide)).2
  · rw [a.conn]; exact h.2.1 _ _ (connRW e 1624 (by decide)).1
  · rw [a.conn,h.2.2.1]; exact (connRW e 1624 (by decide)).2
  · rw [a.output,h.2.2.1]; exact (stackRW e 24 (by decide)).2
  · rw [a.conn,a.size]; exact fun _ x y => e.privateStack _ (frameWord s 32 (by decide) y) x
  · rw [a.conn,a.output]; exact fun _ x y => e.privateStack _ (frameWord s 24 (by decide) y) x
  · rw [a.size,a.output]
    rintro _ ⟨j,rfl⟩
    change ¬Contains _ _ (address (address (frame s) 32) j.val)
    rw [addr_add]
    exact addrApart (k := 24) (by decide) (by omega) (by omega)
  · rw [a.conn]; exact fun _ x y => (e.separate _ (.inr y)).2.2.1 x
  · rw [a.output]; exact fun _ x y =>
      (e.separate _ (.inl (frameWord s 24 (by decide) y))).2.2.1 x
  · rw [a.link,a.conn]; exact fun _ x y => (e.separate _ (.inr y)).1 (subrange 40 (by decide) x)
  · rw [a.link,a.output]; exact fun _ x y =>
      (e.separate _ (.inl (frameWord s 24 (by decide) y))).1 (subrange 40 (by decide) x)
  · rw [a.stack]; exact al
  · rw [a.link]; exact resume.1
  · rw [a.link]; exact resume.2.1
  · rw [a.link]; intro j bad
    have wrong : BitVec.ofNat 64 (4*j.val) = 14696#64 := by bv_omega
    have den := congrArg BitVec.toNat wrong
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at den
    change 4*j.val = 14696 at den
    omega

structure Resume (b : Word) (s t : State) (q : Request) : Prop extends Fixed s t where
  pc : t.pc = b+40
  memory : t.mem = booked s q
  result : t.readReg64 .x0 = status q

theorem noiseResult (e : CallBoundary b s q) (a : NoiseArgs b s t q)
    (entry : NoiseOut.ARM64.Entry (b-14656) t) :
    ∃ u, NoiseOut.ARM64.Run (b-14656) t u ∧ Resume b s u q := by
  obtain ⟨u,r,pc,result,mem,stack,live,amb,regs⟩ := NoiseOut.ARM64.actualRoute _ _ entry
  have f := fields e a
  have eq : NoiseOut.ARM64.result t = reservation q := by
    rw [NoiseOut.ARM64.result,f.lengths,f.mode,f.wanted,reservation,(size e.valid).1]
  refine ⟨u,r.trace,⟨⟨live,stack.trans a.stack,amb.trans a.other,?_⟩,pc.trans a.link,?_,?_⟩⟩
  · intro i hi h29 h30 h31
    refine Eq.trans ?_ (a.regs i hi h29 h30 h31)
    simp only [State.readReg64,h31,if_false,beq_iff_eq]
    apply regs
    simp only [List.mem_cons,List.not_mem_nil]
    intro eq; rcases eq with rfl|rfl|rfl|rfl|h <;> first | contradiction | revert hi; decide
  · rw [mem,NoiseOut.ARM64.expectedMemory,eq,f.mode,a.memory,a.conn,a.output,booked,book]
    cases reservation q <;> rfl
  · rw [result,NoiseOut.ARM64.expectedStatus,eq,status]; cases reservation q <;> rfl

end Libp2p.ConnOut.ARM64
