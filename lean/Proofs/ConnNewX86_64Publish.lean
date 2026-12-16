import Proofs.ConnNewX86_64Receive
namespace Libp2p.ConnNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem publishRow (e : Boundary r b s q) (d : Live s t (b+183))
    (mem : t.mem = m) (nz : slot q ≠ 0) (args : Args s t q)
    (st : Stable (Rest s q) (saved s) m)
    (hs : read m (ptr s+704) = q.handshake) (live : read m (ptr s+1584) = q.live) :
    ∃ u, Part r b s q (publishPath) t u ∧ Live s u (b+267) ∧ u.mem = publish write (ptr s) q m ∧
      Stable (Rest s q) (saved s) (publish write (ptr s) q m) := by
  have regs := d.regs
  unfold Kept at regs
  obtain ⟨x,y,z⟩ := args
  have a0 := e.flagsR
  have a8 := e.timeR
  have f := readArg e st 0 (by decide)
  simp [word,e.fields.flags] at f
  have im0 := loaded e (allChanges st)
  have h0 := st
  have t0 := hs
  have l0 := live
  have g0 := (rowGrant e nz 8 (by decide)).2
  have h1 := rowRest e h0 nz 8 (by decide) q.flags
  have im1 := loaded e (allChanges h1)
  have l1 := (beforeRow e nz 1584 (by decide) 8 (by decide) q.flags).trans l0
  have t1 := (beforeRow e nz 704 (by decide) 8 (by decide) q.flags).trans t0
  have g1 := (rowGrant e nz 16 (by decide)).2
  have h2 := rowRest e h1 nz 16 (by decide) (-1)
  have im2 := loaded e (allChanges h2)
  have l2 := (beforeRow e nz 1584 (by decide) 16 (by decide) (-1)).trans l1
  have t2 := (beforeRow e nz 704 (by decide) 16 (by decide) (-1)).trans t1
  have g2 := (rowGrant e nz 1520 (by decide)).2
  have h3 := rowRest e h2 nz 1520 (by decide) (-1)
  have im3 := loaded e (allChanges h3)
  have l3 := (beforeRow e nz 1584 (by decide) 1520 (by decide) (-1)).trans l2
  have t3 := (beforeRow e nz 704 (by decide) 1520 (by decide) (-1)).trans t2
  have g3 := (rowGrant e nz 1464 (by decide)).2
  have h4 := rowRest e h3 nz 1464 (by decide) (-1)
  have im4 := loaded e (allChanges h4)
  have l4 := (beforeRow e nz 1584 (by decide) 1464 (by decide) (-1)).trans l3
  have t4 := (beforeRow e nz 704 (by decide) 1464 (by decide) (-1)).trans t3
  have g4 := (rowGrant e nz 1544 (by decide)).2
  have h5 := rowRest e h4 nz 1544 (by decide) (-1)
  have im5 := loaded e (allChanges h5)
  have l5 := (beforeRow e nz 1584 (by decide) 1544 (by decide) (-1)).trans l4
  have t5 := (beforeRow e nz 704 (by decide) 1544 (by decide) (-1)).trans t4
  have g5 := (rowGrant e nz 64 (by decide)).2
  have h6 := rowRest e h5 nz 64 (by decide) (deadline q)
  have im6 := loaded e (allChanges h6)
  have l6 := (beforeRow e nz 1584 (by decide) 64 (by decide) (deadline q)).trans l5
  have r704 := (e.stateRights 704 (fixed e.valid (by decide))).1
  have r1584 := (e.stateRights 1584 (fixed e.valid (by decide))).1
  have g6 := (e.stateRights 1584 (fixed e.valid (by decide))).2
  have final : Stable (Rest s q) (saved s) (publish write (ptr s) q m) :=
    wrote h6 (fun _ h => .inr (.inr (.inl (sub 1584 (fixed e.valid (by decide)) h))))
  have sw : slot q + ptr s = ptr s + slot q := BitVec.add_comm _ _
  have sw' (n : Word) : slot q + (ptr s+n) = ptr s + (slot q+n) :=
    by rw [← BitVec.add_assoc,sw,BitVec.add_assoc]
  have now' := (readArg e h5 8 (by decide)).trans e.fields.time
  simp [deadline,publish,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at x y z a0 a8 f now' im0 g0 im1 g1 im2 g2 im3 g3 im4 g4 im5 g5 im6 r704 r1584 g6 t5 l6 sw sw' final
  let path := publishPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+267) ∧ (roll t path).mem = publish write (ptr s) q m ∧
      Stable (Rest s q) (saved s) (publish write (ptr s) q m) := by
    simp [path,publishPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      show q.flags &&& 1024#64 = quic q from rfl,x,y,z,a0,a8,f,now',im0,g0,im1,g1,im2,g2,im3,g3,im4,g4,im5,g5,im6,r704,r1584,g6,t5,l6,sw,sw',final,publish,deadline,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (publishPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.ConnNew.X86_64
