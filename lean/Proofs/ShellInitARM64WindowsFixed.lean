import Proofs.ShellInitARM64WindowsLoops
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def Values (s : State) (m : Memory) :=
  m.read64 (layout s) = word (required (params s)) ∧
  m.read64 (layout s+8) = (params s).capacity ∧
  m.read64 (layout s+16) = rounded (params s) ∧
  m.read64 (layout s+24) = stride (params s) ∧
  m.read64 (layout s+32) = pollOffset ∧
  m.read64 (layout s+40) = entriesOffset (params s)

theorem install {old : Memory} (e : Boundary b s) (prior : Stable (owned s) s.mem old)
    (room : Room (context s) (size s) (params s)) (values : Values s m)
    (h : SlotDone b s old m v) :
    ∃ u, Single b v (fixedTrace b s) u ∧ RecordInv b s old (params s).capacity.toNat
      (header store (params s) m (context s)) (context s + entriesOffset (params s)) u := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,s0,ctx,sock⟩ := h
  obtain ⟨_,v1,v2,v3,v4,v5⟩ := values
  have stable := thenWrite prior (expand s0)
  have im := loaded e stable
  have cap := room.space
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ctx sock
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) e.leafStackAligned
  have f1 : Fits (context s) (size s).toNat (context s+8) 8 := ⟨8,by omega,rfl⟩
  have w1 := access e (thenWrite prior (expand s0)) f1
  have s1 := storeFit (v:=(params s).capacity) s0 f1
  have im1 := loaded e (thenWrite prior (expand s1))
  have r1 := stable.2.1 _ _ (e.scratch 40 (by decide)).1
  have f2 : Fits (context s) (size s).toNat (context s+16) 8 := ⟨16,by omega,rfl⟩
  have w2 := access e (thenWrite prior (expand s1)) f2
  have s2 := storeFit (v:=rounded (params s)) s1 f2
  have im2 := loaded e (thenWrite prior (expand s2))
  have r2 := stable.2.1 _ _ (e.scratch 48 (by decide)).1
  have f3 : Fits (context s) (size s).toNat (context s+24) 8 := ⟨24,by omega,rfl⟩
  have w3 := access e (thenWrite prior (expand s2)) f3
  have s3 := storeFit (v:=stride (params s)) s2 f3
  have im3 := loaded e (thenWrite prior (expand s3))
  have r3 := stable.2.1 _ _ (e.scratch 56 (by decide)).1
  have f4 : Fits (context s) (size s).toNat (context s+32) 8 := ⟨32,by omega,rfl⟩
  have w4 := access e (thenWrite prior (expand s3)) f4
  have s4 := storeFit (v:=0) s3 f4
  have im4 := loaded e (thenWrite prior (expand s4))
  have r4 := stable.2.1 _ _ (e.scratch 64 (by decide)).1
  have f5 : Fits (context s) (size s).toNat (context s+80) 8 := ⟨80,by omega,rfl⟩
  have w5 := access e (thenWrite prior (expand s4)) f5
  have s5 := storeFit (v:=pollOffset) s4 f5
  have im5 := loaded e (thenWrite prior (expand s5))
  have r5 := stable.2.1 _ _ (e.scratch 72 (by decide)).1
  have f6 : Fits (context s) (size s).toNat (context s+88) 8 := ⟨88,by omega,rfl⟩
  have w6 := access e (thenWrite prior (expand s5)) f6
  have s6 := storeFit (v:=entriesOffset (params s)) s5 f6
  have im6 := loaded e (thenWrite prior (expand s6))
  have f7 : Fits (context s) (size s).toNat (context s+96) 8 := ⟨96,by omega,rfl⟩
  have w7 := access e (thenWrite prior (expand s6)) f7
  have s7 := storeFit (v:=0) s6 f7
  have im7 := loaded e (thenWrite prior (expand s7))
  simp [word,store,layout,BitVec.add_assoc,State.spAligned] at vec al w1 im1 v1 r1 w2 im2 v2 r2 w3 im3 v3 r3 w4 im4 v4 r4 w5 im5 v5 r5 w6 im6 w7 im7 s7
  apply execute (xs:=fixedPath)
  simp only [RecordInv,StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,entryAt,
    noneSocket,fixedPath,fixedTrace,ip,live,stk,
    mem,ctx,sock,im,tp,vec,
    al,w1,im1,v1,r1,w2,
    im2,v2,r2,w3,im3,v3,
    r3,w4,im4,v4,r4,w5,
    im5,v5,r5,w6,im6,w7,
    im7,s7,layout,header,BitVec.ofNat_toNat]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert lo hi;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert lo hi;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert lo hi;decide
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    have g7 : j ≠ 7#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g2,g3,g4,g6,g7,reg j lo hi]

end Libp2p.ShellInit.ARM64.Windows
