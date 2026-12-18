import Proofs.OnPartialSendX86_64Read
namespace Libp2p.OnPartialSend.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


def gridPath : List (Fin 57) := [32, 33, 34]

theorem grid (e : Boundary r b s q) (d : Live s t (b+162)) (mem : t.mem = located b s q) (val : t.regs.rax = topic q) :
    ∃ u, Part r b s q (gridPath) t u ∧ Live s u (b+179) ∧ u.mem = located b s q ∧ ptr u = ptr s ∧ u.regs.rax = topic q ∧ u.regs.rcx = peer q * word q.key.entries.length := by
  have regs := d.regs
  unfold Kept at regs
  have st := restStack (locationSafe b s q) q
  have im := loaded e (allChanges st)
  have g0 := (e.stack 0 (by decide)).1
  have g24 := (e.stack 24 (by decide)).1
  have gt := (e.topicsR)
  have addr := keep0 e st
  have px := peerRead b s q
  have ct := (stateRead e (scratchWrites (locationSafe b s q)) 1352 (by have := e.valid.key.header;omega)).trans e.fields.topics
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im addr px ct gt g0 g24 val
  let path := gridPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+179) ∧ (roll t path).mem = located b s q ∧ ptr (roll t path) = ptr s ∧ (roll t path).regs.rax = topic q ∧ (roll t path).regs.rcx = peer q * word q.key.entries.length := by
    simp [path,gridPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,addr,px,ct,gt,g0,g24,val,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (gridPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

def gridAddrPath : List (Fin 57) := [35, 36, 37, 38]

theorem gridAddr (e : Boundary r b s q) (d : Live s t (b+179)) (mem : t.mem = located b s q) (val : t.regs.rax = topic q) (p : ptr t = ptr s)
    (x : t.regs.rcx = peer q * word q.key.entries.length) :
    ∃ u, Part r b s q (gridAddrPath) t u ∧ Live s u (b+196) ∧ u.mem = located b s q ∧ u.regs.rax = topicAddr (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have st := restStack (locationSafe b s q) q
  have im := loaded e (allChanges st)
  have gt := (e.matrixR)
  have ct := (stateRead e (scratchWrites (locationSafe b s q)) 1360 (by have := e.valid.key.header;omega)).trans e.fields.matrix
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im gt ct p x val
  let path := gridAddrPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+196) ∧ (roll t path).mem = located b s q ∧ (roll t path).regs.rax = topicAddr (ptr s) q := by
    simp [path,gridAddrPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,gt,ct,p,x,val,topicAddr,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag] <;> ac_rfl
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (gridAddrPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

def checkMembershipPath : List (Fin 57) := [39, 40, 41]

theorem checkMembership (e : Boundary r b s q) (d : Live s t (b+196)) (mem : t.mem = located b s q) (addr : t.regs.rax = topicAddr (ptr s) q)
    (good : connected q) (hit : found q) :
    ∃ u, Part r b s q (checkMembershipPath) t u ∧ Live s u (if q.membership &&& 8#64 = 0#64 then b+219 else b+205) ∧ u.mem = located b s q := by
  have regs := d.regs
  unfold Kept at regs
  have st := restStack (locationSafe b s q) q
  have im := loaded e (allChanges st)
  have gt := (e.subR good hit)
  have value := subscriptionRead e good hit (scratchWrites (locationSafe b s q))
  have ca : canonical (b+219#64) = true := e.cMeta
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im gt value addr ca
  let path := checkMembershipPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.membership &&& 8#64 = 0#64 then b+219 else b+205) ∧ (roll t path).mem = located b s q := by
    by_cases hz : q.membership &&& 8#64 = 0#64 <;> simp [path,checkMembershipPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,gt,value,addr,ca,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (checkMembershipPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnPartialSend.X86_64
