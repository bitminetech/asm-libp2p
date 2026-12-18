import Proofs.ShellAcceptPendingARM64WindowsWorkspace
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {j : Nat} {fd : Word} {old : Memory}

def clear1 (s : State) (q : Request) (m : Memory) :=
  store m (events s+word (q.cursor+24)) (0)

def clear2 (s : State) (q : Request) (m : Memory) :=
  store (clear1 s q m) (events s+word (q.cursor+32)) (0)

def clear3 (s : State) (q : Request) (m : Memory) :=
  store (clear2 s q m) (events s+word (q.cursor+40)) (0)

def clear4 (s : State) (q : Request) (m : Memory) :=
  store (clear3 s q m) (events s+word (q.cursor+48)) (0)

theorem clearStep (e : Boundary b s q) (good : Good s q old m)
    (hdr : Header s q m) (space : 56 ≤ q.room) (_hj : j < 16)
    (h : StateAt b s 168 m v) (c : cursor s q v)
    (loc : v.readReg64 (.gpr 23) = events s + word q.cursor)
    (slot : v.readReg64 (.gpr 22) = slotPtr s j) (token : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (clearTrace b s (events s + word q.cursor)) u ∧
      StateAt b s 176 (clear4 s q m) u ∧
      Good s q (clear4 s q old) (clear4 s q m) ∧ Header s q (clear4 s q m) ∧
      cursor s q u ∧ u.readReg64 (.gpr 23) = events s + word q.cursor ∧
      u.readReg64 (.gpr 22) = slotPtr s j ∧ u.readReg64 (.gpr 24) = fd := by
  have hi : q.cursor+56 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ q.cursor := by unfold Request.cursor; have := e.valid.header; omega
  have g0 := good.recordWord e (q.cursor+24) (by omega) (0)
  have h0 := hdr.later e (q.cursor+24) (by omega) (0) (by omega)
  have w0 := e.data (q.cursor+24) 8 (by omega)
  have g1 := g0.recordWord e (q.cursor+32) (by omega) (0)
  have h1 := h0.later e (q.cursor+32) (by omega) (0) (by omega)
  have w1 := e.data (q.cursor+32) 8 (by omega)
  have g2 := g1.recordWord e (q.cursor+40) (by omega) (0)
  have h2 := h1.later e (q.cursor+40) (by omega) (0) (by omega)
  have w2 := e.data (q.cursor+40) 8 (by omega)
  have g3 := g2.recordWord e (q.cursor+48) (by omega) (0)
  have h3 := h2.later e (q.cursor+48) (by omega) (0) (by omega)
  have w3 := e.data (q.cursor+48) 8 (by omega)
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e good.stable
  suffices ∃ u, Single b v (clearTrace b s (events s + word q.cursor)) u ∧
      StateAt b s 176 (clear4 s q m) u ∧ cursor s q u ∧
      u.readReg64 (.gpr 23) = events s+word q.cursor ∧ u.readReg64 (.gpr 22) = slotPtr s j ∧ u.readReg64 (.gpr 24) = fd by
    obtain ⟨u,path,atEnd,rest⟩ := this
    exact ⟨u,path,atEnd,g3,h3,rest⟩
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv loc slot token
  have im1 := loaded e g1.stable
  have wr1 := g1.stable.2.2.1
  have im3 := loaded e g3.stable
  have wr3 := g3.stable.2.2.1
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store] at w0 w1 im1 wr1 w2 w3 im3 wr3
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=clearPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    clearPath,clearTrace,ip,live,stk,mem,
    ct,ev,nv,loc,slot,token,
    im,BitVec.ofNat_add,store,tp,vec,clear1,
    clear2,clear3,clear4,al,good.stable.2.2.1,w0,
    w1,im1,wr1,w2,w3,im3,
    wr3]
  exact ⟨reg,vec⟩

def record1 (s : State) (_q : Request) (j : Nat) (fd : Word) (m : Memory) :=
  store m (slotPtr s j) (fd)

def record2 (s : State) (q : Request) (j : Nat) (fd : Word) (m : Memory) :=
  store (record1 s q j fd m) (events s+word (q.cursor)) (56)

def record3 (s : State) (q : Request) (j : Nat) (fd : Word) (m : Memory) :=
  store (record2 s q j fd m) (events s+word (q.cursor+8)) (1)

def record4 (s : State) (q : Request) (j : Nat) (fd : Word) (m : Memory) :=
  store (record3 s q j fd m) (events s+word (q.cursor+16)) (fd)

def record5 (s : State) (q : Request) (j : Nat) (fd : Word) (m : Memory) :=
  store (record4 s q j fd m) (events s+word (16)) (word (q.count+56))

theorem recordStep (e : Boundary b s q) (good : Good s q old m)
    (hdr : Header s q m) (space : 56 ≤ q.room) (hj : j < 16)
    (h : StateAt b s 192 m v) (c : cursor s q v)
    (loc : v.readReg64 (.gpr 23) = events s + word q.cursor)
    (slot : v.readReg64 (.gpr 22) = slotPtr s j) (token : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (recordTrace b s (slotPtr s j) (events s + word q.cursor)) u ∧
      StateAt b s 224 (record5 s q j fd m) u ∧
      Good s q (record5 s q j fd old) (record5 s q j fd m) := by
  have hi : q.cursor+56 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ q.cursor := by unfold Request.cursor; have := e.valid.header; omega
  obtain ⟨g0,h0⟩ := pendingChange e good hdr hj fd
  have w0 := (e.table j hj).2
  have g1 := g0.recordWord e (q.cursor) (by omega) (56)
  have h1 := h0.later e (q.cursor) (by omega) (56) (by omega)
  have w1 := e.data (q.cursor) 8 (by omega)
  have g2 := g1.recordWord e (q.cursor+8) (by omega) (1)
  have h2 := h1.later e (q.cursor+8) (by omega) (1) (by omega)
  have w2 := e.data (q.cursor+8) 8 (by omega)
  have g3 := g2.recordWord e (q.cursor+16) (by omega) (fd)
  have h3 := h2.later e (q.cursor+16) (by omega) (fd) (by omega)
  have w3 := e.data (q.cursor+16) 8 (by omega)
  have g4 := g3.recordWord e (16) (by omega) (word (q.count+56))
  have w4 := e.data (16) 8 (by omega)
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e good.stable
  suffices ∃ u, Single b v (recordTrace b s (slotPtr s j) (events s + word q.cursor)) u ∧
      StateAt b s 224 (record5 s q j fd m) u by
    obtain ⟨u,path,atEnd⟩ := this
    exact ⟨u,path,atEnd,g4⟩
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv loc slot token
  have im0 := loaded e g0.stable
  have wr0 := g0.stable.2.2.1
  have im2 := loaded e g2.stable
  have wr2 := g2.stable.2.2.1
  have im3 := loaded e g3.stable
  have wr3 := g3.stable.2.2.1
  have im4 := loaded e g4.stable
  have wr4 := g4.stable.2.2.1
  have count := h3.2.2
  have rd := g3.stable.2.1 _ _ (e.header 16 (by decide))
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store] at w0 im0 wr0 w1 w2 im2 wr2 w3 im3 wr3 w4 im4 wr4 count rd
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=recordPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    recordPath,recordTrace,ip,live,stk,mem,
    ct,ev,nv,loc,slot,token,
    im,BitVec.ofNat_add,store,tp,vec,record1,
    record2,record3,record4,record5,al,good.stable.2.2.1,
    w0,im0,wr0,w1,w2,im2,
    wr2,w3,im3,wr3,w4,im4,
    wr4,count,rd]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g11 : j ≠ 11#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g9,g10,g11,reg j hj]

end Libp2p.ShellAcceptPending.ARM64.Windows
