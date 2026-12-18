import Proofs.ShellListenARM64WindowsStart
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


theorem chooseFamily (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 60 m v) (c : cursor s q v) :
    ∃ u, Single b v (familyTestTrace b s ++ (if q.address.family = 6 then ipv6Trace b s else [])) u ∧
      StateAt b s 80 m u ∧ cursor s q u ∧ u.readReg64 .x0 = family .windows q := by
  obtain ⟨x,step,atNext,cur,fam⟩ := familyTestStep e safe h c
  by_cases v6 : q.address.family = 6
  · rw [if_pos v6] at atNext ⊢
    obtain ⟨u,path,uh,uc,dom⟩ := ipv6Step e safe atNext cur
    exact ⟨u,singleAppend step path,uh,uc,by rw [dom,family,v6];rfl⟩
  · rw [if_neg v6] at atNext ⊢
    rw [List.append_nil]
    exact ⟨x,step,atNext,cur,by rw [fam,family,ShellSockaddr.nativeFamily,if_neg (fun h => v6 (beq_iff_eq.mp h))];rfl⟩

theorem keepSocketStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 108 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 .x0 = fd)
    (domain : v.readReg64 (.gpr 22) = family .windows q) :
    ∃ u, Single b v (keepSocketTrace b s) u ∧
      StateAt b s 112 m u ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧ u.readReg64 (.gpr 22) = family .windows q := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec val domain ct ev nv
  apply execute (xs:=keepSocketPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    keepSocketPath,keepSocketTrace,ip,live,stk,mem,
    im,tp,vec,val,domain,ct,
    ev,nv]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g24 : j ≠ 24#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g24,reg j hj]
theorem v6TestStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 144 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd)
    (domain : v.readReg64 (.gpr 22) = family .windows q) :
    ∃ u, Single b v (v6TestTrace b s) u ∧
      StateAt b s (if q.address.family = 6 then 152 else 184) m u ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec val domain ct ev nv
  apply execute (xs:=v6TestPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    v6TestPath,v6TestTrace,ip,live,stk,mem,
    im,tp,vec,val,domain,ct,
    ev,nv]
  all_goals rcases e.valid.family with f|f <;> simp [f,family,ShellSockaddr.nativeFamily,VarintLength.ARM64.compareFlags,AddWithCarry64]
  all_goals exact ⟨reg,vec⟩

end Libp2p.ShellListen.ARM64.Windows
