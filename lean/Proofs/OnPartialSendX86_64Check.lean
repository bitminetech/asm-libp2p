import Proofs.OnPartialSendX86_64Lookup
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



theorem combine {x y : Cpu} {left right : List (Fin 57)}
    (h : Part r b s q left t x) (g : Part r b s q right x y) :
    Part r b s q (left++right) t y := by
  unfold Part at *
  rw [List.map_append]
  exact h.append g
def resolvePeerPath : List (Fin 57) := [12, 13, 14]

theorem resolvePeer (e : Boundary r b s q) (d : Live s t (b+63)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.regs.rdx = peer q) (hh : t.regs.rcx = q.handle) :
    ∃ u, Part r b s q (resolvePeerPath) t u ∧ Live s u (b+81) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = peer q ∧ u.regs.rax = slotOffset q ∧ u.regs.r9 = peerAddr (ptr s) q ∧ u.regs.rcx = q.handle := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (stagedAll s)
  have state := (readFixed e 1328 (by have := e.valid.key.header; omega) (stagedAll s)).trans e.fields.start
  have sr := e.startFieldR

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im state sr p src ix hh
  let path := resolvePeerPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+81) ∧ (roll t path).mem = staged s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = peer q ∧ (roll t path).regs.rax = slotOffset q ∧ (roll t path).regs.r9 = peerAddr (ptr s) q ∧ (roll t path).regs.rcx = q.handle := by
    simp [path,resolvePeerPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,state,sr,p,src,ix,hh,peerAddr,slotOffset,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (resolvePeerPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

def peerGenerationPath : List (Fin 57) := [15, 16, 17]

theorem peerGeneration (e : Boundary r b s q) (d : Live s t (b+81)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.regs.rdx = peer q) (slot : t.regs.rax = slotOffset q) (ap : t.regs.r9 = peerAddr (ptr s) q) (hh : t.regs.rcx = q.handle) :
    ∃ u, Part r b s q (peerGenerationPath) t u ∧ Live s u (b+98) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = peer q ∧ u.regs.rax = slotOffset q ∧ u.regs.r9 = peerAddr (ptr s) q ∧ u.regs.rcx = expected q := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (stagedAll s)

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im p src ix slot ap hh
  let path := peerGenerationPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+98) ∧ (roll t path).mem = staged s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = peer q ∧ (roll t path).regs.rax = slotOffset q ∧ (roll t path).regs.r9 = peerAddr (ptr s) q ∧ (roll t path).regs.rcx = expected q := by
    simp [path,peerGenerationPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,p,src,ix,slot,ap,hh,expected,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (peerGenerationPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

def comparePeerPath : List (Fin 57) := [18, 19]

theorem comparePeer (e : Boundary r b s q) (d : Live s t (b+98)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.regs.rdx = peer q) (slot : t.regs.rax = slotOffset q) (ap : t.regs.r9 = peerAddr (ptr s) q) (hh : t.regs.rcx = expected q) (range : index q < q.peers.count) :
    ∃ u, Part r b s q (comparePeerPath) t u ∧ Live s u (if q.header (row q) = expected q then b+107 else b+264) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = peer q ∧ u.regs.rax = slotOffset q ∧ u.regs.r9 = peerAddr (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (stagedAll s)
  have hv := headerValue e range
  have gr := (e.peerRowR range)
  have ca : canonical (b+264#64) = true := e.cQuit

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im p src ix slot ap hh hv gr ca
  let path := comparePeerPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.header (row q) = expected q then b+107 else b+264) ∧ (roll t path).mem = staged s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = peer q ∧ (roll t path).regs.rax = slotOffset q ∧ (roll t path).regs.r9 = peerAddr (ptr s) q := by
    by_cases hz : q.header (row q) = expected q <;> simp [path,comparePeerPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,p,src,ix,slot,ap,hh,hv,gr,ca,hz,OnStreamClose.X86_64.neFlag,show ∀ x : Word, x = q.header (row q) ↔ q.header (row q) = x from fun x => eq_comm,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (comparePeerPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem checkPeer (e : Boundary r b s q) (d : Live s t (b+63)) (mem : t.mem = staged s)
    (range : index q < q.peers.count) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.regs.rdx = peer q) (hh : t.regs.rcx = q.handle) :
    ∃ u, Part r b s q checkPath t u ∧ Live s u (if q.header (row q) = expected q then b+107 else b+264) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = peer q ∧ u.regs.rax = slotOffset q ∧ u.regs.r9 = peerAddr (ptr s) q := by
  obtain ⟨v,g,h,m,p,src,ix,slot,ap,hh⟩ := resolvePeer e d mem p src ix hh
  obtain ⟨y,k,h,m,p,src,ix,slot,ap,hh⟩ := peerGeneration e h m p src ix slot ap hh
  obtain ⟨z,x,rest⟩ := comparePeer e h m p src ix slot ap hh range
  exact ⟨z,combine g (combine k x),rest⟩

end Libp2p.OnPartialSend.X86_64
