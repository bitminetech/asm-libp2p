import Proofs.ScoreDuplicateX86_64Start
namespace Libp2p.ScoreDuplicate.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem readEntry (e : Boundary r b s q) (d : Live s t (b+20)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r1 : arg t = arg s) (r3 : t.regs.rcx = seenAddr (ptr s) q) :
    ∃ u, Part r b s q (readPath) t u ∧ Live s u (if q.status = 0#64 then b+160 else b+37) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = seenAddr (ptr s) q ∧ u.regs.rdx = q.status ∧ u.regs.r8 = word q.peer ∧ u.regs.r9 = packed q := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have g0 := e.statusR
  have g1 := e.peerR
  have g2 := e.packedR
  have hs := readStatus e
  have hc := readCombined e
  have hp : read (saved s) (arg s) = word q.peer := by
    simpa only [word,BitVec.add_zero] using readArg e 0 (by decide)
      |>.trans (show read s.mem (arg s+word 0) = _ by simpa using e.fields.peer)
  have ca : canonical (b+160#64) = true := e.cPending

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r1 r3 g0 g1 g2 hs hc hp ca
  let path := readPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.status = 0#64 then b+160 else b+37) ∧ (roll t path).mem = saved s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rcx = seenAddr (ptr s) q ∧ (roll t path).regs.rdx = q.status ∧ (roll t path).regs.r8 = word q.peer ∧ (roll t path).regs.r9 = packed q := by
    by_cases hz : q.status = 0#64 <;> simp [path,readPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r1,r3,g0,g1,g2,hs,hc,hp,ca,hz,OnStreamClose.X86_64.neFlag,OnStreamClose.X86_64.eqFlag,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (readPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem checkInvalid (e : Boundary r b s q) (d : Live s t (b+37)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r1 : arg t = arg s) (r3 : t.regs.rcx = seenAddr (ptr s) q) (r4 : t.regs.rdx = q.status) (r5 : t.regs.r8 = word q.peer) (r6 : t.regs.r9 = packed q) :
    ∃ u, Part r b s q (checkPath) t u ∧ Live s u (if q.status = 2#64 then b+129 else b+51) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = seenAddr (ptr s) q ∧ u.regs.rdx = q.status ∧ u.regs.r8 = word q.peer ∧ u.regs.r9 = word q.topic := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have bits := topicBits e.valid
  have ca : canonical (b+129#64) = true := e.cReject

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r1 r3 r4 r5 r6 bits ca
  let path := checkPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.status = 2#64 then b+129 else b+51) ∧ (roll t path).mem = saved s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rcx = seenAddr (ptr s) q ∧ (roll t path).regs.rdx = q.status ∧ (roll t path).regs.r8 = word q.peer ∧ (roll t path).regs.r9 = word q.topic := by
    by_cases hz : q.status = 2#64 <;> simp [path,checkPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r1,r3,r4,r5,r6,bits,ca,hz,OnStreamClose.X86_64.neFlag,OnStreamClose.X86_64.eqFlag,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (checkPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem checkValid (e : Boundary r b s q) (d : Live s t (b+51)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r1 : arg t = arg s) (r3 : t.regs.rcx = seenAddr (ptr s) q) (r4 : t.regs.rdx = q.status) (r5 : t.regs.r8 = word q.peer) (r8 : t.regs.r9 = word q.topic) :
    ∃ u, Part r b s q (statusPath) t u ∧ Live s u (if q.status = 1#64 then b+61 else b+208) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = seenAddr (ptr s) q ∧ u.regs.r8 = word q.peer ∧ u.regs.r9 = word q.topic := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have ca : canonical (b+208#64) = true := e.cQuit

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r1 r3 r4 r5 r8 ca
  let path := statusPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.status = 1#64 then b+61 else b+208) ∧ (roll t path).mem = saved s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rcx = seenAddr (ptr s) q ∧ (roll t path).regs.r8 = word q.peer ∧ (roll t path).regs.r9 = word q.topic := by
    by_cases hz : q.status = 1#64 <;> simp [path,statusPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r1,r3,r4,r5,r8,ca,hz,OnStreamClose.X86_64.neFlag,OnStreamClose.X86_64.eqFlag,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (statusPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.ScoreDuplicate.X86_64
