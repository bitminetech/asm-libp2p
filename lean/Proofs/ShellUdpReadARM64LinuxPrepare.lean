import Proofs.ShellUdpReadARM64LinuxStart
namespace Libp2p.ShellUdpRead.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {p : Request} {dest : Word}
def prepared (s : State) (m : Memory) := store m (desc s+128) 128

theorem prepareStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 64 m v) (c : cursor s q v)
    (lo : v.readReg64 (.gpr 10) = word p.offset)
    (hi : v.readReg64 (.gpr 11) = word p.count) :
    ∃ u, Single b v (prepareTrace b s) u ∧
      StateAt b s 80 (prepared s m) u ∧ cursor s q u ∧ u.readReg64 (.gpr 23) = events s + word p.cursor := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec lo hi ct ev nv dv
  have w := (e.scratch 192 (by decide)).2
  simp [word] at w
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=preparePath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    preparePath,prepareTrace,ip,live,stk,mem,
    im,tp,vec,lo,hi,ct,
    ev,nv,dv,w,Request.cursor,BitVec.ofNat_add,
    desc,prepared,al,safe.2.2.1]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g23,g9,reg j hj]

def outgoing (_s : State) (m : Memory) (_back : Word) :=
  m

def args (_s : State) (m : Memory) :=
  m

theorem receiveStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 80 m v) (c : cursor s q v)
    (ptr : v.readReg64 (.gpr 23) = dest) :
    ∃ u, Single b v (receiveTrace b s) u ∧
      u.pc = api b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.pc + 4 = resume b ∧
      cursor s q u ∧ u.readReg64 (.gpr 23) = dest ∧ u.mem = outgoing s (args s m) (resume b) ∧
      u.readReg64 .x0 = q.socket ∧
      u.readReg64 .x1 = dest+64 ∧
      u.readReg64 (.gpr 2) = 2048 ∧
      u.readReg64 (.gpr 3) = 64 ∧
      u.readReg64 (.gpr 4) = desc s ∧
      u.readReg64 (.gpr 5) = desc s+128 ∧
      u.readReg64 (.gpr 8) = 207 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv,dv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dv ptr
  apply execute (xs:=receivePath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    receivePath,receiveTrace,args,outgoing,ct,ev,
    nv,dv,ip,live,stk,mem,
    im,resume,api,ptr,desc,BitVec.sub_eq_add_neg,
    tp,vec]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert hj;decide
    have g5 : j ≠ 5#5 := by intro hz;subst j;revert hj;decide
    have g8 : j ≠ 8#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g5,g8,reg j hj]

end Libp2p.ShellUdpRead.ARM64.Linux
