import Proofs.StreamAbortX86_64Pending
namespace Libp2p.StreamAbort.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 660000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem streamEvents {q : StreamReset.Request} (same : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi)
    (stack : s.regs.rsp = t.regs.rsp) : StreamReset.X86_64.events b s q = StreamReset.X86_64.events b t q := by
  have go (xs : List StreamReset.Node) : StreamReset.X86_64.visits b s q xs = StreamReset.X86_64.visits b t q xs := by
    induction xs with
    | nil => simp [StreamReset.X86_64.visits,StreamReset.X86_64.exitPath,StreamReset.X86_64.frame,StreamReset.X86_64.slot,same,stack]
    | cons h xs ih => simp only [StreamReset.X86_64.visits,StreamReset.X86_64.before,StreamReset.X86_64.resume,StreamReset.X86_64.middle,StreamReset.X86_64.frame,StreamReset.X86_64.slot,same,stack,ih]
  simp only [StreamReset.X86_64.events,StreamReset.X86_64.entry,StreamReset.X86_64.frame,StreamReset.X86_64.slot,same,input,stack,go]

theorem restore (e : Boundary r b s q) (pc : t.rip = b+153) (live : t.ms = none)
    (sp : t.regs.rsp = s.regs.rsp-8) (kept : Kept s t)
    (st : Stable (owned s q) s.mem t.mem) (status : t.regs.rax = 0) :
    ∃ u, Segment r b t (exitPath b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  have im := loaded e st
  have can := e.canonicalRet
  have rr := st.read (p:=s.regs.rsp) (fun _ h z => (e.separate _ z).2.2 h)
  let tail : List (Fin 43) := [41,42]
  simp only [ret] at can
  have proof : Located b t tail ∧ trace t tail = exitPath b s ∧ Preserved s (roll t tail) ∧
      (roll t tail).regs.rax = 0 ∧ (roll t tail).mem = t.mem := by
    simp [tail,exitPath,Preserved,roll,trace,Located,offsets,effect,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,BitVec.add_assoc,sp,pc,live,im,rr,ret,can,status,BitVec.sub_add_cancel,
      (show s.regs.rsp-8#64+16#64 = s.regs.rsp+8#64 by bv_omega)]
    exact kept
  have run := proof.1.run e.code (by rw [proof.2.1];simp [exitPath,permits,e.retR])
  rw [proof.2.1] at run
  exact ⟨_,run,proof.2.2⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q ∧
      StreamReset.X86_64.Safe (b+160) (nested b s q) q.reset.nodes ∧
      (StreamReset.X86_64.events (b+160) (nested b s q) q.reset).length ≤ 17 + 942*q.reset.nodes.length := by
  let u := roll s (path q)
  obtain ⟨loc,tr,ok,pc,live,p,a,sp,mem,kept⟩ := check e
  have enter := loc.run e.code (tr.symm ▸ ok)
  rw [tr] at enter
  have call := e.resetEntry u pc live p a sp mem
  obtain ⟨v,run,abi,status,out,foot,safe⟩ := StreamReset.X86_64.verified call
  have st := guardFrame e sp p mem foot
  have back : StreamReset.X86_64.ret u = b+153 := by
    unfold StreamReset.X86_64.ret
    change u.mem = linked b s q at mem
    change u.regs.rsp = frame s at sp
    rw [sp,mem]
    simp only [linked,write,readStored]
  have stack : v.regs.rsp = s.regs.rsp-8 := abi.2.2.1.trans (by
    change u.regs.rsp = frame s at sp
    rw [sp,frame,BitVec.sub_add_cancel])
  have regs : Kept s v := by
    have mid : Kept s u := kept
    have fin := abi.1
    exact ⟨fin.1.trans mid.1,
      fin.2.1.trans mid.2.1,
      fin.2.2.1.trans mid.2.2.1,
      fin.2.2.2.1.trans mid.2.2.2.1,
      fin.2.2.2.2.1.trans mid.2.2.2.2.1,
      fin.2.2.2.2.2.1.trans mid.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.2.2.2.1.trans mid.2.2.2.2.2.2.2.2.2.1,
      fin.2.2.2.2.2.2.2.2.2.2.trans mid.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨t,exit,pr,z,m⟩ := restore e (abi.2.1.trans back) abi.2.2.2 stack regs st status
  refine ⟨t,⟨u,v,enter,run,exit⟩,pr,z,m.trans (out.trans ?_),?_,?_,?_⟩
  · change u.regs.rdi = s.regs.rdi at p
    change u.mem = linked b s q at mem
    change u.regs.rsp = frame s at sp
    unfold result StreamReset.X86_64.result StreamReset.X86_64.spills StreamReset.X86_64.initialFrame
      StreamReset.X86_64.marshal StreamReset.X86_64.frame StreamReset.X86_64.slot
    rw [p,mem,sp]
    rfl
  · unfold Footprint; rw [m]; exact st
  · unfold StreamReset.X86_64.Safe StreamReset.X86_64.middle StreamReset.X86_64.frame StreamReset.X86_64.slot at safe ⊢
    change u.regs.rdi = s.regs.rdi at p
    change u.regs.rsp = frame s at sp
    rw [p,sp] at safe
    exact safe
  · have lim := StreamReset.X86_64.bound run
    have same : StreamReset.X86_64.events (b+160) u q.reset =
        StreamReset.X86_64.events (b+160) (nested b s q) q.reset := by
      apply streamEvents
      · exact p
      · exact a
      · exact sp
    rwa [same] at lim

end Libp2p.StreamAbort.X86_64
