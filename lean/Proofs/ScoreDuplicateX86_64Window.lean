import Proofs.ScoreDuplicateX86_64Dispatch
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


theorem below (f : Flags) (a b : Val) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  have h := OnStreamClose.X86_64.aeFlag f a b
  simp [Cc.eval,BitVec.lt_def] at h ⊢
  exact h

theorem inWindow (e : Boundary r b s q) (d : Live s t (b+61)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r1 : arg t = arg s) (r3 : t.regs.rcx = seenAddr (ptr s) q) (r5 : t.regs.r8 = word q.peer) (r8 : t.regs.r9 = word q.topic) :
    ∃ u, Part r b s q (windowPath) t u ∧ Live s u (if q.window.toNat < (18446744073709551616 - q.validated.toNat + q.now.toNat) % 18446744073709551616 then b+208 else b+98) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ u.regs.r8 = word q.peer ∧ u.regs.r9 = word q.topic := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have g0 := e.startFieldR
  have g1 := e.windowR
  have g2 := e.nowR
  have g3 := e.validatedR
  have hs := (readFixed e 1344 (by have := e.valid.header; omega) (savedAll s)).trans e.fields.start
  have hcomb := readWindow e
  have hv := readValidated e
  have hn := (readArg e 32 (by decide)).trans e.fields.now
  simp only [topicAddr,word,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 q.start) (BitVec.ofNat 64 q.topic * 456#64)] at hcomb g1
  have ca : canonical (b+208#64) = true := e.cQuit

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r1 r3 r5 r8 g0 g1 g2 g3 hs hcomb hv hn ca
  let path := windowPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.window.toNat < (18446744073709551616 - q.validated.toNat + q.now.toNat) % 18446744073709551616 then b+208 else b+98) ∧ (roll t path).mem = saved s ∧ ptr (roll t path) = ptr s ∧ (roll t path).regs.r8 = word q.peer ∧ (roll t path).regs.r9 = word q.topic := by
    by_cases hz : q.window.toNat < (18446744073709551616 - q.validated.toNat + q.now.toNat) % 18446744073709551616 <;> simp [path,windowPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r1,r3,r5,r8,g0,g1,g2,g3,hs,hcomb,hv,hn,ca,hz,OnStreamClose.X86_64.neFlag,HeapAlloc.X86_64.geFlag,below,topicAddr,BitVec.add_comm _ s.regs.rdi,BitVec.lt_def,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (windowPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem newPeer (e : Boundary r b s q) (d : Live s t (b+160)) (mem : t.mem = saved s) (r1 : arg t = arg s) (r3 : t.regs.rcx = seenAddr (ptr s) q) (r5 : t.regs.r8 = word q.peer) (r6 : t.regs.r9 = packed q) (pend : q.status = 0) :
    ∃ u, Part r b s q (pendingPath) t u ∧ Live s u (if member q = 0#64 then b+170 else b+208) ∧ u.mem = saved s ∧ arg u = arg s ∧ u.regs.rcx = seenAddr (ptr s) q ∧ u.regs.r8 = word q.peer ∧ u.regs.r9 = packed q := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have g0 := e.presentR
  have hp := (readArg e 16 (by decide)).trans (e.fields.present pend)
  have ca : canonical (b+208#64) = true := e.cQuit

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r1 r3 r5 r6 g0 hp ca
  let path := pendingPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if member q = 0#64 then b+170 else b+208) ∧ (roll t path).mem = saved s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rcx = seenAddr (ptr s) q ∧ (roll t path).regs.r8 = word q.peer ∧ (roll t path).regs.r9 = packed q := by
    by_cases hz : member q = 0#64 <;> simp [path,pendingPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r1,r3,r5,r6,g0,hp,ca,hz,OnStreamClose.X86_64.neFlag,HeapAlloc.X86_64.geFlag,below,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (pendingPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem hasSpace (e : Boundary r b s q) (d : Live s t (b+170)) (mem : t.mem = saved s) (r1 : arg t = arg s) (r3 : t.regs.rcx = seenAddr (ptr s) q) (r5 : t.regs.r8 = word q.peer) (r6 : t.regs.r9 = packed q) :
    ∃ u, Part r b s q (capacityPath) t u ∧ Live s u (if 12 ≤ q.entries.length then b+208 else b+180) ∧ u.mem = saved s ∧ u.regs.rcx = seenAddr (ptr s) q ∧ u.regs.r8 = word q.peer ∧ u.regs.r9 = packed q ∧ u.regs.rax = count q := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have g0 := e.countR
  have hcomb := (readArg e 8 (by decide)).trans e.fields.count
  have ca : canonical (b+208#64) = true := e.cQuit

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r1 r3 r5 r6 g0 hcomb ca
  let path := capacityPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if 12 ≤ q.entries.length then b+208 else b+180) ∧ (roll t path).mem = saved s ∧ (roll t path).regs.rcx = seenAddr (ptr s) q ∧ (roll t path).regs.r8 = word q.peer ∧ (roll t path).regs.r9 = packed q ∧ (roll t path).regs.rax = count q := by
    by_cases hz : 12 ≤ q.entries.length <;> simp [path,capacityPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r1,r3,r5,r6,g0,hcomb,ca,hz,OnStreamClose.X86_64.neFlag,HeapAlloc.X86_64.geFlag,below,countFits e.valid,Nat.not_le,Nat.not_lt,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (capacityPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.ScoreDuplicate.X86_64
