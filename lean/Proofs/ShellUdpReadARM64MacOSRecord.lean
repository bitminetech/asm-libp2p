import Proofs.ShellUdpReadSize
import Proofs.ShellUdpReadARM64MacOSWorkspace
namespace Libp2p.ShellUdpRead.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : Request}


variable {old : Memory} {p : Request} {n : Nat}

def mark1 (s : State) (p : Request) (n : Nat) (m : Memory) :=
  store m (events s+word (p.cursor)) (word (size n))

theorem mark1OK (e : Boundary τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (mark1 s p n old) (mark1 s p n m) ∧
      Header s p (mark1 s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  exact ⟨good.recordWord e (p.cursor) (by omega) (word (size n)),
    hdr.later e (p.cursor) (by omega) (word (size n)) (by omega)⟩

def mark2 (s : State) (p : Request) (n : Nat) (m : Memory) :=
  store (mark1 s p n m) (events s+word (p.cursor+8)) (24)

theorem mark2OK (e : Boundary τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (mark2 s p n old) (mark2 s p n m) ∧
      Header s p (mark2 s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  obtain ⟨good,hdr⟩ := mark1OK (n:=n) e good hdr valid ext space
  exact ⟨good.recordWord e (p.cursor+8) (by omega) (24),
    hdr.later e (p.cursor+8) (by omega) (24) (by omega)⟩

def mark3 (s : State) (p : Request) (n : Nat) (m : Memory) :=
  store (mark2 s p n m) (events s+word (p.cursor+16)) (word p.index)

theorem mark3OK (e : Boundary τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (mark3 s p n old) (mark3 s p n m) ∧
      Header s p (mark3 s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  obtain ⟨good,hdr⟩ := mark2OK (n:=n) e good hdr valid ext space
  exact ⟨good.recordWord e (p.cursor+16) (by omega) (word p.index),
    hdr.later e (p.cursor+16) (by omega) (word p.index) (by omega)⟩

def mark4 (s : State) (p : Request) (n : Nat) (m : Memory) :=
  store (mark3 s p n m) (events s+word (p.cursor+56)) (word n)

theorem mark4OK (e : Boundary τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (mark4 s p n old) (mark4 s p n m) ∧
      Header s p (mark4 s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  obtain ⟨good,hdr⟩ := mark3OK (n:=n) e good hdr valid ext space
  exact ⟨good.recordWord e (p.cursor+56) (by omega) (word n),
    hdr.later e (p.cursor+56) (by omega) (word n) (by omega)⟩

def publish (s : State) (p : Request) (n : Nat) (m : Memory) :=
  store (mark4 s p n m) (events s+word (16)) (word (p.count+size n))

theorem publishOK (e : Boundary τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room) :
    Good τ s q (publish s p n old) (publish s p n m) ∧
      Header s (advance p n) (publish s p n m) := by
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  obtain ⟨good,hdr⟩ := mark4OK (n:=n) e good hdr valid ext space
  exact ⟨good.recordWord e (16) (by omega) (word (p.count+size n)),
    hdr.increment n⟩

theorem recordStep (e : Boundary τ b s q) (good : Good τ s q old m)
    (hdr : Header s p m) (valid : Valid p) (ext : p.extent = q.extent) (space : 2112 ≤ p.room)
    (index : q.index = p.index) (bound : n ≤ 2048)
    (h : StateAt b s 140 m v) (c : cursor s q v)
    (loc : v.readReg64 (.gpr 23) = events s + word p.cursor) (len : v.readReg64 (.gpr 24) = word n) :
    ∃ u, Single b v (recordTrace b s (events s + word p.cursor)) u ∧
      StateAt b s 40 (publish s p n m) u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv,dv⟩ := c
  have im := loaded e good.stable
  have hi : p.cursor+2112 ≤ q.extent := by unfold Request.room at space; omega
  have lo : 24 ≤ p.cursor := by unfold Request.cursor; have := valid.header; omega
  have cut := sizeWord n bound
  simp [word] at cut
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dv loc len
  have w0 := e.data (p.cursor) 8 (by omega)
  have g0 := mark1OK (n:=n) e good hdr valid ext space
  have w1 := e.data (p.cursor+8) 8 (by omega)
  have g1 := mark2OK (n:=n) e good hdr valid ext space
  have im1 := loaded e g1.1.stable
  have w2 := e.data (p.cursor+16) 8 (by omega)
  have g2 := mark3OK (n:=n) e good hdr valid ext space
  have im2 := loaded e g2.1.stable
  have w3 := e.data (p.cursor+56) 8 (by omega)
  have g3 := mark4OK (n:=n) e good hdr valid ext space
  have im3 := loaded e g3.1.stable
  have w4 := e.data (16) 8 (by omega)
  have g4 := publishOK (n:=n) e good hdr valid ext space
  have im4 := loaded e g4.1.stable
  have rd := e.header 16 (by decide)
  have count := g3.2.2.2
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store,mark1,mark2,mark3,mark4,publish] at w0 w1 im1 w2 im2 w3 im3 w4 im4 rd count
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  have wr1 := g1.1.stable.2.2.1
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store,mark1,mark2,mark3,mark4,publish] at wr1
  have wr2 := g2.1.stable.2.2.1
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store,mark1,mark2,mark3,mark4,publish] at wr2
  have wr3 := g3.1.stable.2.2.1
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store,mark1,mark2,mark3,mark4,publish] at wr3
  have rd3 := g3.1.stable.2.1 _ _ (e.header 16 (by decide))
  simp [word,BitVec.ofNat_add,BitVec.add_assoc,store,mark1,mark2,mark3,mark4,publish] at rd3
  apply execute (xs:=recordPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    recordPath,recordTrace,ip,live,stk,mem,
    ct,ev,nv,dv,loc,len,
    im,cut,BitVec.ofNat_add,index,store,tp,
    vec,mark1,mark2,mark3,mark4,publish,
    g1.1.stable.2.2.1,g2.1.stable.2.2.1,g3.1.stable.2.2.1,g4.1.stable.2.2.1,w0,w1,
    im1,w2,im2,w3,im3,w4,
    im4,rd,count,al,good.stable.2.2.1,g3.1.stable.2.1,
    wr1,wr2,wr3,rd3]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g11 : j ≠ 11#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g10,g11,reg j hj]

end Libp2p.ShellUdpRead.ARM64.MacOS
