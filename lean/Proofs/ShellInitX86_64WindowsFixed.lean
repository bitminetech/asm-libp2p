import Proofs.ShellInitX86_64WindowsLoops
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def Values (s : Cpu) (m : Mem) :=
  m.readSize .q (layout s) = word (required (params s)) ∧
  m.readSize .q (layout s+8) = (params s).capacity ∧
  m.readSize .q (layout s+16) = rounded (params s) ∧
  m.readSize .q (layout s+24) = stride (params s) ∧
  m.readSize .q (layout s+32) = pollOffset ∧
  m.readSize .q (layout s+40) = entriesOffset (params s)

theorem install {old : Mem} (e : Boundary r b s) (prior : Stable (owned s) s.mem old)
    (room : Room (context s) (size s) (params s)) (values : Values s m)
    (h : SlotDone b s old m v) :
    ∃ u, Single r b v (fixedTrace b s) u ∧ RecordInv b s old (params s).capacity.toNat
      (header store (params s) m (context s)) (context s + entriesOffset (params s)) u := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,s0,ctx,sock⟩ := h
  obtain ⟨_,v1,v2,v3,v4,v5⟩ := values
  have stable := thenWrite prior (expand s0)
  have im := loaded e stable
  have cap := room.space
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  have f1 : Fits (context s) (size s).toNat (context s+8) 8 := ⟨8,by omega,rfl⟩
  have w1 := access e f1
  have s1 := storeFit (v:=(params s).capacity) s0 f1
  have im1 := loaded e (thenWrite prior (expand s1))
  have r1 := (e.scratch 8 (by decide)).1
  have f2 : Fits (context s) (size s).toNat (context s+16) 8 := ⟨16,by omega,rfl⟩
  have w2 := access e f2
  have s2 := storeFit (v:=rounded (params s)) s1 f2
  have im2 := loaded e (thenWrite prior (expand s2))
  have r2 := (e.scratch 16 (by decide)).1
  have f3 : Fits (context s) (size s).toNat (context s+24) 8 := ⟨24,by omega,rfl⟩
  have w3 := access e f3
  have s3 := storeFit (v:=stride (params s)) s2 f3
  have im3 := loaded e (thenWrite prior (expand s3))
  have r3 := (e.scratch 24 (by decide)).1
  have f4 : Fits (context s) (size s).toNat (context s+32) 8 := ⟨32,by omega,rfl⟩
  have w4 := access e f4
  have s4 := storeFit (v:=0) s3 f4
  have im4 := loaded e (thenWrite prior (expand s4))
  have r4 := (e.scratch 32 (by decide)).1
  have f5 : Fits (context s) (size s).toNat (context s+80) 8 := ⟨80,by omega,rfl⟩
  have w5 := access e f5
  have s5 := storeFit (v:=pollOffset) s4 f5
  have im5 := loaded e (thenWrite prior (expand s5))
  have r5 := (e.scratch 40 (by decide)).1
  have f6 : Fits (context s) (size s).toNat (context s+88) 8 := ⟨88,by omega,rfl⟩
  have w6 := access e f6
  have s6 := storeFit (v:=entriesOffset (params s)) s5 f6
  have im6 := loaded e (thenWrite prior (expand s6))
  have f7 : Fits (context s) (size s).toNat (context s+96) 8 := ⟨96,by omega,rfl⟩
  have w7 := access e f7
  have s7 := storeFit (v:=0) s6 f7
  have im7 := loaded e (thenWrite prior (expand s7))
  simp [word,store,layout,BitVec.add_assoc] at k8 w1 im1 v1 r1 w2 im2 v2 r2 w3 im3 v3 r3 w4 im4 v4 r4 w5 im5 v5 r5 w6 im6 w7 im7 s7
  apply execute (xs:=fixedPath) e
  simp only [RecordInv,StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,entryAt,noneSocket,fixedPath,fixedTrace,
    ip,live,stk,mem,ctx,sock,
    im,k0,k1,k2,k3,k4,
    k5,k6,k7,k8,w1,im1,
    v1,r1,w2,im2,v2,r2,
    w3,im3,v3,r3,w4,im4,
    v4,r4,w5,im5,v5,r5,
    w6,im6,w7,im7,s7,layout,
    header,BitVec.ofNat_toNat]
  exact BitVec.add_comm _ _

end Libp2p.ShellInit.X86_64.Windows
