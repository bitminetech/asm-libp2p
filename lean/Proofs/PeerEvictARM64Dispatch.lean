import Proofs.PeerEvictARM64Visit

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient compareFlags compare_carry)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request} {i : Nat}

theorem loop (e : CallBoundary b s q) (n : Nat) (bound : n ≤ q.count) (h : Invariant b s t q n) :
    ∃ u, Segment b t (scan b s q n) u ∧ Invariant b s u q 0 := by
  induction n generalizing t with
  | zero => exact ⟨t,.stop _,h⟩
  | succ n ih =>
    have step : ∃ u, Segment b t (visit b s q n) u ∧ Invariant b s u q n := by
      by_cases r : retained q n
      · by_cases le : (q.entry n).expires ≤ expiry q (winner q (n+1))
        · exact choose e h bound r le
        exact later e h bound r le
      exact skip e h bound r
    obtain ⟨u,visitRun,inv⟩ := step
    obtain ⟨v,body,done⟩ := ih (by omega) inv
    exact ⟨v,visitRun.append body,done⟩

theorem search (e : CallBoundary b s q) :
    ∃ t, Segment b s (initial b s ++ scan b s q q.count) t ∧ Invariant b s t q 0 := by
  obtain ⟨u,pre,inv⟩ := init e
  obtain ⟨t,body,done⟩ := loop e q.count (Nat.le_refl _) inv
  exact ⟨t,pre.append body,done⟩

structure Args (b : Word) (s u : State) (q : Request) (i : Nat) : Prop extends Fixed s u where
  pc : u.pc = b+208
  memory : u.mem = marked s q
  shape : u.readReg64 .x0 = s.readReg64 .x0
  row : u.readReg64 .x1 = topicRow (s.readReg64 .x1) q i
  slot : u.readReg64 .x2 = peer (s.readReg64 .x2) i
  ret : u.readReg64 .lr = b+104

theorem absent (e : CallBoundary b s q) (h : Invariant b s t q 0) (hit : selected q = none) :
    ∃ u, Segment b t (dispatch b s q) u ∧ Fixed s u ∧ u.pc = b+104 ∧ u.mem = marked s q := by
  let path : List (Fin 29) := [6, 18, 19]
  have g := (saved s).2.2.1 _ 8 |>.trans e.write
  have im := loaded e (saved s)
  have im2 := loaded e (markStable s q)
  have g2 := (markStable s q).2.1 _ _ (e.header 0 (by decide))
  have word := (stableHeader e (markStable s q)).1
  have best : t.readReg64 .x5 = result q := h.best
  have cnt : t.readReg64 .x4 = 0#64 := h.count
  have zero := number_bound e.valid 0
  change result q = 0#64 ↔ selected q = none at zero
  have flag : result q = 0#64 := by simpa [hit] using zero.mpr hit
  have shape := h.shape
  have rows := h.rows
  have peers := h.peers
  have out := h.output
  have stride := h.stride
  have tag : result q - 1#64 = -1#64 := by simp [result,hit,number,decrease]
  simp [State.readReg64,RegFile.read,marked] at g im2 g2 word best cnt shape rows peers out stride
  rw [flag] at im2
  have loc : Located b t path := by
    simp [path,Located,scalar,allowed,address,r64,State.setPC,State.setMem,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,h.live,h.pc,h.memory,im,im2,cnt,g,g2,best,flag,out,shape]
  have record : trace b t path = dispatch b s q := by
    simp [path,trace,dispatch,scalar,accesses,instructions,PeerRelease.ARM64.accesses,
      evalAddrMode,MemWidth.bytes,address,r64,State.setPC,State.setMem,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,h.pc,cnt,out,best,flag,hit,shape]
  refine ⟨_,record ▸ loc.run,?_⟩
  refine ⟨?_,?_,?_⟩
  · apply Fixed.mk
    all_goals try simp [path,roll,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,best,cnt,flag]
    · exact h.live
    · exact h.stack
    · simpa [ambient] using h.other
    intro j hj a c d
    have prev := h.regs j hj a c d
    have small (k : BitVec 5) (hs : k.toNat < 16) : j ≠ k := by intro eq; subst j; omega
    simp [State.readReg64,RegFile.read,d] at prev
    simp [path,roll,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      Reg.lr,RegFile.read,RegFile.write,d,c,small 1#5 (by decide),small 2#5 (by decide),
      small 4#5 (by decide),small 5#5 (by decide),prev,cnt,best,flag]
  all_goals simp [path,roll,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,
    State.readReg64,Reg.lr,RegFile.read,RegFile.write,h.memory,marked,cnt,best,flag,out,shape,rows,
    peers,stride,word,tag,peer_equation,row_equation]

theorem found (e : CallBoundary b s q) (h : Invariant b s t q 0) (hit : selected q = some i) :
    ∃ u, Segment b t (dispatch b s q) u ∧ Args b s u q i := by
  let path : List (Fin 29) := [6, 18, 19, 20, 21, 22, 23, 24, 25]
  have g := (saved s).2.2.1 _ 8 |>.trans e.write
  have im := loaded e (saved s)
  have im2 := loaded e (markStable s q)
  have g2 := (markStable s q).2.1 _ _ (e.header 0 (by decide))
  have word := (stableHeader e (markStable s q)).1
  have best : t.readReg64 .x5 = result q := h.best
  have cnt : t.readReg64 .x4 = 0#64 := h.count
  have zero := number_bound e.valid 0
  change result q = 0#64 ↔ selected q = none at zero
  have flag : result q ≠ 0#64 := by simpa [hit] using mt zero.mp (by simp [hit])
  have shape := h.shape
  have rows := h.rows
  have peers := h.peers
  have out := h.output
  have stride := h.stride
  have tag : result q - 1#64 = BitVec.ofNat 64 i := by simp [result,hit,number,decrease]
  simp [State.readReg64,RegFile.read,marked] at g im2 g2 word best cnt shape rows peers out stride
  skip
  have loc : Located b t path := by
    simp [path,Located,scalar,allowed,address,r64,State.setPC,State.setMem,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,h.live,h.pc,h.memory,im,im2,cnt,g,g2,best,flag,out,shape]
  have record : trace b t path = dispatch b s q := by
    simp [path,trace,dispatch,scalar,accesses,instructions,PeerRelease.ARM64.accesses,
      evalAddrMode,MemWidth.bytes,address,r64,State.setPC,State.setMem,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,h.pc,cnt,out,best,flag,hit,shape]
  refine ⟨_,record ▸ loc.run,?_⟩
  apply Args.mk
  · apply Fixed.mk
    all_goals try simp [path,roll,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,best,cnt,flag]
    · exact h.live
    · exact h.stack
    · simpa [ambient] using h.other
    intro j hj a c d
    have prev := h.regs j hj a c d
    have small (k : BitVec 5) (hs : k.toNat < 16) : j ≠ k := by intro eq; subst j; omega
    simp [State.readReg64,RegFile.read,d] at prev
    simp [path,roll,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      Reg.lr,RegFile.read,RegFile.write,d,c,small 1#5 (by decide),small 2#5 (by decide),
      small 4#5 (by decide),small 5#5 (by decide),prev,cnt,best,flag]
  all_goals simp [path,roll,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,
    State.readReg64,Reg.lr,RegFile.read,RegFile.write,h.memory,marked,cnt,best,flag,out,shape,rows,
    peers,stride,word,tag,peer_equation,row_equation]

end Libp2p.PeerEvict.ARM64
