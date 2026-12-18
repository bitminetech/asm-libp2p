import Proofs.ShellBindX86_64WindowsWorkspace
namespace Libp2p.ShellBind.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


def clear1 (s : Cpu) (m : Mem) := store m (result s+word 0) 0

theorem clear1Frame (s : Cpu) (q : Request) (m : Mem) :
    Stable (Working s q) m (clear1 s m) :=
  (reflStable (Working s q) m).word (v:=0)
    (p:=result s+word 0) (fun _ hit => .inr (.inr (slice (by decide : 0+8 ≤ 48) hit)))

def clear2 (s : Cpu) (m : Mem) := store (clear1 s m) (result s+word 8) 0

theorem clear2Frame (s : Cpu) (q : Request) (m : Mem) :
    Stable (Working s q) m (clear2 s m) :=
  (clear1Frame s q m).word (v:=0)
    (p:=result s+word 8) (fun _ hit => .inr (.inr (slice (by decide : 8+8 ≤ 48) hit)))

def clear3 (s : Cpu) (m : Mem) := store (clear2 s m) (result s+word 16) 0

theorem clear3Frame (s : Cpu) (q : Request) (m : Mem) :
    Stable (Working s q) m (clear3 s m) :=
  (clear2Frame s q m).word (v:=0)
    (p:=result s+word 16) (fun _ hit => .inr (.inr (slice (by decide : 16+8 ≤ 48) hit)))

def clear4 (s : Cpu) (m : Mem) := store (clear3 s m) (result s+word 24) 0

theorem clear4Frame (s : Cpu) (q : Request) (m : Mem) :
    Stable (Working s q) m (clear4 s m) :=
  (clear3Frame s q m).word (v:=0)
    (p:=result s+word 24) (fun _ hit => .inr (.inr (slice (by decide : 24+8 ≤ 48) hit)))

def clear5 (s : Cpu) (m : Mem) := store (clear4 s m) (result s+word 32) 0

theorem clear5Frame (s : Cpu) (q : Request) (m : Mem) :
    Stable (Working s q) m (clear5 s m) :=
  (clear4Frame s q m).word (v:=0)
    (p:=result s+word 32) (fun _ hit => .inr (.inr (slice (by decide : 32+8 ≤ 48) hit)))

def clear6 (s : Cpu) (m : Mem) := store (clear5 s m) (result s+word 40) 0

theorem clear6Frame (s : Cpu) (q : Request) (m : Mem) :
    Stable (Working s q) m (clear6 s m) :=
  (clear5Frame s q m).word (v:=0)
    (p:=result s+word 40) (fun _ hit => .inr (.inr (slice (by decide : 40+8 ≤ 48) hit)))

theorem clearStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 26 m v) (c : cursor s q v) :
    ∃ u, Single r b v (clearTrace b s) u ∧
      StateAt b s 57 (clear6 s m) u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w0 := e.data 0 (by decide)
  have st0 := thenWrite safe (widen (clear1Frame s q m) (fun _ hit => hit.inside))
  have im0 := loaded e st0
  have w1 := e.data 8 (by decide)
  have st1 := thenWrite safe (widen (clear2Frame s q m) (fun _ hit => hit.inside))
  have im1 := loaded e st1
  have w2 := e.data 16 (by decide)
  have st2 := thenWrite safe (widen (clear3Frame s q m) (fun _ hit => hit.inside))
  have im2 := loaded e st2
  have w3 := e.data 24 (by decide)
  have st3 := thenWrite safe (widen (clear4Frame s q m) (fun _ hit => hit.inside))
  have im3 := loaded e st3
  have w4 := e.data 32 (by decide)
  have st4 := thenWrite safe (widen (clear5Frame s q m) (fun _ hit => hit.inside))
  have im4 := loaded e st4
  have w5 := e.data 40 (by decide)
  simp [word,store,clear1,clear2,clear3,clear4,clear5,clear6] at w0 im0 w1 im1 w2 im2 w3 im3 w4 im4 w5
  apply execute (xs:=clearPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,clearPath,
    clearTrace,ip,live,stk,mem,ct,
    ev,nv,im,k6,k7,k8,
    clear1,clear2,clear3,clear4,clear5,clear6,
    w0,im0,w1,im1,w2,im2,
    w3,im3,w4,im4,w5]

end Libp2p.ShellBind.X86_64.Windows
