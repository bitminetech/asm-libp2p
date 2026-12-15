import Proofs.ConnOutARM64Setup
import Proofs.MsPutARM64Equal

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

theorem byteRW (e : CallBoundary b s q) (a : Word) (h : stackByte s a ∨ connByte s a) :
    s.mem.canRead a 1 = true ∧ s.mem.canWrite a 1 = true := by
  apply e.rw
  intro j
  have : j.val = 0 := by omega
  simpa [address,this] using h

theorem msBoundary (e : CallBoundary b s q) (a : MsArgs b s t) :
    MsPut.ARM64.CallBoundary (b-1568) t q.message := by
  have h : Stable (stackByte s) s.mem t.mem := a.memory.symm ▸ savedStable s
  have im : MsPut.ARM64.HasImage (b-1568) t.mem :=
    MsPutImage e.ms (fun j => h.2.2.2 _ fun ha => (e.separate _ (.inl ha)).2.1 ⟨j,rfl⟩)
  have resume := loaded e h (fun _ => Or.inl) ⟨6,by decide⟩
  have lo := e.lower
  have span := frameBound e
  have al := frameAlignment e
  have hdr (k : Nat) (hk : k+8 ≤ 16) :
      t.mem.read64 (address (s.readReg64 .x2) k) = s.mem.read64 (address (s.readReg64 .x2) k) :=
    h.read64 (fun i hi ha => (e.separate _ (.inl ha)).2.2.2.1
      (subrange k hk ⟨⟨i,hi⟩,rfl⟩))
  have hdr0 := hdr 0 (by decide)
  simp [address] at hdr0
  constructor
  · exact im
  · simp [BitVec.toNat_sub]; omega
  · exact a.pc
  · exact a.live
  · exact e.valid.1
  · rw [a.slice,hdr0]; exact e.data.1
  · rw [a.slice]; exact (hdr 8 (by decide)).trans e.data.2.1
  · intro i hi
    rw [a.source]
    exact (h.read8 _ (fun ha => (e.separate _ (.inl ha)).2.2.2.2.1
      (sourceWithin _ hi))).trans (e.data.2.2.1 _ hi)
  · rw [a.slice]; exact h.2.1 _ _ e.header.1
  · rw [a.slice]; exact h.2.1 _ _ e.header.2
  · intro i hi; rw [a.source]; exact h.2.1 _ _ (e.body _ hi)
  · rw [a.buffer,h.2.2.1]; exact (stackRW e 32 (by decide)).2
  · rw [a.buffer]; intro p hp; rw [h.2.2.1]
    exact (byteRW e p (.inl (stageByte s hp))).2
  · rw [a.slice]; exact e.sliceSpan
  · rw [a.slice]; exact e.sliceAlign
  · rw [a.source]; exact e.sourceSpan
  · rw [a.source]; exact e.sourceAlign
  · rw [a.buffer]; simp [BitVec.toNat_add]; omega
  · rw [a.buffer]; simp [BitVec.toNat_add]; omega
  · rw [a.stack]; exact al
  · rw [a.buffer,a.source,a.slice,a.link]
    intro p hp
    have x := e.separate _ (.inl (stageByte s hp))
    exact ⟨x.2.1,x.2.2.2.2.1,x.2.2.2.1,fun he => x.1 (subrange 24 (by decide) he)⟩
  · rw [a.link]; intro j bad
    have wrong : BitVec.ofNat 64 (4*j.val) = 1592#64 := by bv_omega
    have den := congrArg BitVec.toNat wrong
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at den
    change 4*j.val = 1592 at den
    omega
  · rw [a.link]; exact resume.2.1
  · rw [a.link]; exact resume.1

theorem msResult (a : MsArgs b s t) (entry : MsPut.ARM64.CallBoundary (b-1568) t q.message) :
    ∃ u, MsPut.ARM64.Run (b-1568) t u q.message ∧ Framed b s u q := by
  have h := MsPut.ARM64.call_execution entry
  have abi := MsPut.ARM64.abi_roll t (MsPut.ARM64.callSites q.message)
  refine ⟨_,?_,⟨⟨?_,?_,abi.1.trans a.other,?_⟩,h.2.1.trans a.link,?_⟩⟩
  · rw [MsPut.ARM64.Run, ← h.2.2.2.2.2]; exact h.1.observed
  · exact (congrArg State.status abi.1).trans a.live
  · exact (congrArg State.sp abi.1).trans a.stack
  · intro i hi h29 h30 h31
    refine (abi.2 i ?_).trans (a.regs i hi h29 h30 h31)
    simp only [List.mem_cons,List.not_mem_nil] ; intro eq; rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> first | contradiction | revert hi; decide
  · rw [h.2.2.2.1,MsPut.ARM64.expected,a.buffer,a.memory]; rfl

theorem getConn (v : Valid q) (s : State) :
    (stage s q).read64 (frame s+16) = s.readReg64 .x0 := by
  refine ((stageStable v s).read64 ?_).trans (readWordWrite _ _ _)
  intro j hj
  rw [show PeerEvict.ARM64.address (frame s+16) j = address (frame s) (16+j) from addr_add _ 16 _]
  exact addrApart (k := 32) (by decide) (by omega) (by omega)

def middleSites : List (Fin 26) := [6,7,8,9]

theorem betweenCalls (e : CallBoundary b s q) (a : Framed b s t q) :
    ∃ u, Segment b t (between b s) u ∧ NoiseArgs b s u q := by
  have h : Stable (stackByte s) s.mem t.mem := a.memory.symm ▸ stagedStable e.valid s
  have im := loaded e h (fun _ => Or.inl)
  have al := spAlignedOf t (a.stack.symm ▸ frameAlignment e)
  have g := h.2.1 _ _ (stackRW e 16 (by decide)).1
  simp [State.spAligned,a.stack,address] at al g
  have loc : Located b t middleSites := by
    simp [middleSites,Located,allowed,scalar,address,r64,State.setPC,State.writeReg64,
      State.spAligned,State.readReg64,RegFile.read,RegFile.write,
      a.pc,a.live,a.stack,im,al,g]
  have recd : trace b t middleSites = between b s := by
    simp [middleSites,trace,between,scalar,address,r64,accesses,instructions,MsPut.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      evalAddrMode,a.pc,a.stack,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  refine ⟨_,recd ▸ loc.run,?_⟩
  apply NoiseArgs.mk
  · refine ⟨a.live,a.stack,a.other,?_⟩
    intro i hi h29 h30 h31
    have small (k : BitVec 5) (h : k.toNat < 16) : i ≠ k := by intro eq; subst i; omega
    refine Eq.trans ?_ (a.regs i hi h29 h30 h31)
    simp [roll,middleSites,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      Reg.lr,Reg.x0,Reg.x1,Reg.x2,RegFile.read,RegFile.write,h30,h31,small 0#5 (by decide),
      small 1#5 (by decide),small 2#5 (by decide)]
  all_goals simp [roll,middleSites,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,RegFile.read,RegFile.write,a.stack,a.memory]
  exact getConn e.valid s

end Libp2p.ConnOut.ARM64
