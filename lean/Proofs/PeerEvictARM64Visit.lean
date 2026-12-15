import Proofs.ShellAddressARM64Steps
import Proofs.PeerEvictARM64Setup

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient compareFlags compare_carry)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request} {i : Nat}

theorem nonzero (v : Valid q) (lt : i < q.count) : BitVec.ofNat 64 (i+1) ≠ 0#64 := by
  have := v.2
  unfold PeerAt.maxPeers at this
  intro h
  have z := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem decrease (i : Nat) : BitVec.ofNat 64 (i+1) - 1#64 = BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem stateFlag (x : BitVec 32) :
    (AddWithCarry32 x 4294967293#32 true).2.z = decide (x = 2#32) := by
  change (ShellAddress.ARM64.compare32 x 2#32).z = _
  rw [ShellAddress.ARM64.compare32_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]

theorem higher (x y : Word) :
    ((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z) =
      decide (¬x ≤ y) := by
  change ((compareFlags x y).c && !(compareFlags x y).z) = _
  rw [compare_carry,ShellSize.ARM64.compare_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq,BitVec.le_def]
  rw [← BitVec.toNat_inj]
  omega

theorem skip (e : CallBoundary b s q) (h : Invariant b s t q (i+1)) (lt : i < q.count)
    (keep : ¬ retained q i) :
    ∃ u, Segment b t (visit b s q i) u ∧ Invariant b s u q i := by
  let path : List (Fin 29) := [6, 7, 8, 9, 10, 11]
  have nz := nonzero e.valid lt
  have dec := decrease i
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have im := loaded e (saved s)
  have g := e.reads i lt
  have g1 := (saved s).2.1 _ _ g.1
  have g2 := (saved s).2.1 _ _ g.2
  obtain ⟨state,exp⟩ := tableRead e i lt
  have count := h.count
  have best := h.best
  have least := h.least
  have stride := h.stride
  have ptr := h.peers
  have cur : winner q i = winner q (i+1) := by rw [winner_step q lt]; simp [keep]
  have ca := keep
  unfold retained at ca
  simp [State.readReg64,RegFile.read,Reg.x2,Reg.x4,Reg.x5,Reg.x6,Reg.x7,peer_equation] at count best least stride ptr state exp g1 g2
  have proof : Located b t path ∧ trace b t path = visit b s q i ∧ Invariant b s (roll b t path) q i := by
    refine ⟨?_,?_,?_⟩
    all_goals try apply Invariant.mk
    case toFixed =>
      apply Fixed.mk
      all_goals try simp [path,roll,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,
        State.readReg32,State.readReg64,RegFile.read,RegFile.write,count,nz,stateFlag,ptr,stride,
        decrease,h.memory,state,exp,ca,higher,least,h.live,h.stack,ambient]
      case other => simpa [ambient,h.live,h.stack] using h.other
      intro j hj a c d
      have prev := h.regs j hj a c d
      have small (k : BitVec 5) (hs : k.toNat < 16) : j ≠ k := by intro eq; subst j; omega
      simp [State.readReg64,RegFile.read,d] at prev
      simp [path,roll,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.readReg32,
        State.readReg64,RegFile.read,RegFile.write,d,small 4#5 (by decide),small 5#5 (by decide),
        small 6#5 (by decide),small 8#5 (by decide),small 9#5 (by decide),prev,count,nz,stateFlag,
        ptr,stride,decrease,h.memory,state,exp,ca,higher,least]
    all_goals
      simp [path,roll,trace,visit,Located,allowed,accesses,PeerRelease.ARM64.accesses,evalAddrMode,
        MemWidth.bytes,instructions,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.readReg32,
        State.readReg64,RegFile.read,RegFile.write,im,h.pc,h.live,h.memory,count,best,least,stride,ptr,
        decrease,nz,peer_equation,inc,g1,g2,state,exp,cur,keep,ca,stateFlag,higher]
    all_goals try exact inc
    all_goals try rfl
    all_goals first | exact h.shape | exact h.rows | exact h.peers | exact h.output | rfl
  exact ⟨_,proof.2.1 ▸ proof.1.run,proof.2.2⟩

theorem later (e : CallBoundary b s q) (h : Invariant b s t q (i+1)) (lt : i < q.count)
    (keep : retained q i) (gt : ¬ (q.entry i).expires ≤ expiry q (winner q (i+1))) :
    ∃ u, Segment b t (visit b s q i) u ∧ Invariant b s u q i := by
  let path : List (Fin 29) := [6, 7, 8, 9, 10, 11, 12, 13, 14]
  have nz := nonzero e.valid lt
  have dec := decrease i
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have im := loaded e (saved s)
  have g := e.reads i lt
  have g1 := (saved s).2.1 _ _ g.1
  have g2 := (saved s).2.1 _ _ g.2
  obtain ⟨state,exp⟩ := tableRead e i lt
  have count := h.count
  have best := h.best
  have least := h.least
  have stride := h.stride
  have ptr := h.peers
  have cur : winner q i = winner q (i+1) := by rw [winner_step q lt]; simp [keep,gt]
  have ca := keep
  unfold retained at ca
  simp [State.readReg64,RegFile.read,Reg.x2,Reg.x4,Reg.x5,Reg.x6,Reg.x7,peer_equation] at count best least stride ptr state exp g1 g2
  have proof : Located b t path ∧ trace b t path = visit b s q i ∧ Invariant b s (roll b t path) q i := by
    refine ⟨?_,?_,?_⟩
    all_goals try apply Invariant.mk
    case toFixed =>
      apply Fixed.mk
      all_goals try simp [path,roll,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,
        State.readReg32,State.readReg64,RegFile.read,RegFile.write,count,nz,stateFlag,ptr,stride,
        decrease,h.memory,state,exp,ca,higher,least,gt,h.live,h.stack,ambient]
      case other => simpa [ambient,h.live,h.stack] using h.other
      intro j hj a c d
      have prev := h.regs j hj a c d
      have small (k : BitVec 5) (hs : k.toNat < 16) : j ≠ k := by intro eq; subst j; omega
      simp [State.readReg64,RegFile.read,d] at prev
      simp [path,roll,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.readReg32,
        State.readReg64,RegFile.read,RegFile.write,d,small 4#5 (by decide),small 5#5 (by decide),
        small 6#5 (by decide),small 8#5 (by decide),small 9#5 (by decide),prev,count,nz,stateFlag,
        ptr,stride,decrease,h.memory,state,exp,ca,higher,least,gt]
    all_goals
      simp [path,roll,trace,visit,Located,allowed,accesses,PeerRelease.ARM64.accesses,evalAddrMode,
        MemWidth.bytes,instructions,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.readReg32,
        State.readReg64,RegFile.read,RegFile.write,im,h.pc,h.live,h.memory,count,best,least,stride,ptr,
        decrease,nz,peer_equation,inc,g1,g2,state,exp,cur,keep,ca,stateFlag,higher,gt]
    all_goals try exact inc
    all_goals try rfl
    all_goals first | exact h.shape | exact h.rows | exact h.peers | exact h.output | rfl
  exact ⟨_,proof.2.1 ▸ proof.1.run,proof.2.2⟩

theorem choose (e : CallBoundary b s q) (h : Invariant b s t q (i+1)) (lt : i < q.count)
    (keep : retained q i) (le : (q.entry i).expires ≤ expiry q (winner q (i+1))) :
    ∃ u, Segment b t (visit b s q i) u ∧ Invariant b s u q i := by
  let path : List (Fin 29) := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  have nz := nonzero e.valid lt
  have dec := decrease i
  have inc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  have im := loaded e (saved s)
  have g := e.reads i lt
  have g1 := (saved s).2.1 _ _ g.1
  have g2 := (saved s).2.1 _ _ g.2
  obtain ⟨state,exp⟩ := tableRead e i lt
  have count := h.count
  have best := h.best
  have least := h.least
  have stride := h.stride
  have ptr := h.peers
  have cur : winner q i = some i := by rw [winner_step q lt]; simp [keep,le]
  have ca := keep
  unfold retained at ca
  simp [State.readReg64,RegFile.read,Reg.x2,Reg.x4,Reg.x5,Reg.x6,Reg.x7,peer_equation] at count best least stride ptr state exp g1 g2
  have proof : Located b t path ∧ trace b t path = visit b s q i ∧ Invariant b s (roll b t path) q i := by
    refine ⟨?_,?_,?_⟩
    all_goals try apply Invariant.mk
    case toFixed =>
      apply Fixed.mk
      all_goals try simp [path,roll,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,
        State.readReg32,State.readReg64,RegFile.read,RegFile.write,count,nz,stateFlag,ptr,stride,
        decrease,h.memory,state,exp,ca,higher,least,le,h.live,h.stack,ambient]
      case other => simpa [ambient,h.live,h.stack] using h.other
      intro j hj a c d
      have prev := h.regs j hj a c d
      have small (k : BitVec 5) (hs : k.toNat < 16) : j ≠ k := by intro eq; subst j; omega
      simp [State.readReg64,RegFile.read,d] at prev
      simp [path,roll,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.readReg32,
        State.readReg64,RegFile.read,RegFile.write,d,small 4#5 (by decide),small 5#5 (by decide),
        small 6#5 (by decide),small 8#5 (by decide),small 9#5 (by decide),prev,count,nz,stateFlag,
        ptr,stride,decrease,h.memory,state,exp,ca,higher,least,le]
    all_goals
      simp [path,roll,trace,visit,Located,allowed,accesses,PeerRelease.ARM64.accesses,evalAddrMode,
        MemWidth.bytes,instructions,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.readReg32,
        State.readReg64,RegFile.read,RegFile.write,im,h.pc,h.live,h.memory,count,best,least,stride,ptr,
        decrease,nz,peer_equation,inc,g1,g2,state,exp,cur,keep,ca,stateFlag,higher,le]
    all_goals try exact inc
    all_goals try rfl
    all_goals first | exact h.shape | exact h.rows | exact h.peers | exact h.output | rfl
  exact ⟨_,proof.2.1 ▸ proof.1.run,proof.2.2⟩

end Libp2p.PeerEvict.ARM64
