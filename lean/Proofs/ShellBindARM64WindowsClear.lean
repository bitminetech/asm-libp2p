import Proofs.ShellBindARM64WindowsWorkspace
namespace Libp2p.ShellBind.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


def clear1 (s : State) (m : Memory) := store m (result s+word 0) 0

theorem clear1Frame (s : State) (q : Request) (m : Memory) :
    Stable (Working s q) m (clear1 s m) :=
  (reflStable (Working s q) m).word (v:=0)
    (p:=result s+word 0) (fun _ hit => .inr (.inr (slice (by decide : 0+8 ≤ 48) hit)))

def clear2 (s : State) (m : Memory) := store (clear1 s m) (result s+word 8) 0

theorem clear2Frame (s : State) (q : Request) (m : Memory) :
    Stable (Working s q) m (clear2 s m) :=
  (clear1Frame s q m).word (v:=0)
    (p:=result s+word 8) (fun _ hit => .inr (.inr (slice (by decide : 8+8 ≤ 48) hit)))

def clear3 (s : State) (m : Memory) := store (clear2 s m) (result s+word 16) 0

theorem clear3Frame (s : State) (q : Request) (m : Memory) :
    Stable (Working s q) m (clear3 s m) :=
  (clear2Frame s q m).word (v:=0)
    (p:=result s+word 16) (fun _ hit => .inr (.inr (slice (by decide : 16+8 ≤ 48) hit)))

def clear4 (s : State) (m : Memory) := store (clear3 s m) (result s+word 24) 0

theorem clear4Frame (s : State) (q : Request) (m : Memory) :
    Stable (Working s q) m (clear4 s m) :=
  (clear3Frame s q m).word (v:=0)
    (p:=result s+word 24) (fun _ hit => .inr (.inr (slice (by decide : 24+8 ≤ 48) hit)))

def clear5 (s : State) (m : Memory) := store (clear4 s m) (result s+word 32) 0

theorem clear5Frame (s : State) (q : Request) (m : Memory) :
    Stable (Working s q) m (clear5 s m) :=
  (clear4Frame s q m).word (v:=0)
    (p:=result s+word 32) (fun _ hit => .inr (.inr (slice (by decide : 32+8 ≤ 48) hit)))

def clear6 (s : State) (m : Memory) := store (clear5 s m) (result s+word 40) 0

theorem clear6Frame (s : State) (q : Request) (m : Memory) :
    Stable (Working s q) m (clear6 s m) :=
  (clear5Frame s q m).word (v:=0)
    (p:=result s+word 40) (fun _ hit => .inr (.inr (slice (by decide : 40+8 ≤ 48) hit)))

theorem clearStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 32 m v) (c : cursor s q v) :
    ∃ u, Single b v (clearTrace b s) u ∧
      StateAt b s 44 (clear6 s m) u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv
  have w0 := e.data 0 (by decide)
  have w1 := e.data 8 (by decide)
  have st1 := thenWrite safe (widen (clear2Frame s q m) (fun _ hit => hit.inside))
  have im1 := loaded e st1
  have wr1 := st1.2.2.1
  have w2 := e.data 16 (by decide)
  have w3 := e.data 24 (by decide)
  have st3 := thenWrite safe (widen (clear4Frame s q m) (fun _ hit => hit.inside))
  have im3 := loaded e st3
  have wr3 := st3.2.2.1
  have w4 := e.data 32 (by decide)
  have w5 := e.data 40 (by decide)
  simp [word,store,clear1,clear2,clear3,clear4,clear5,clear6] at w0 w1 im1 wr1 w2 w3 im3 wr3 w4 w5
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
    ct,ev,nv,im,tp,vec,
    clear1,clear2,clear3,clear4,clear5,clear6,
    al,safe.2.2.1,w0,w1,im1,wr1,
    w2,w3,im3,wr3,w4,w5]
  exact ⟨reg,vec⟩

end Libp2p.ShellBind.ARM64.Windows
