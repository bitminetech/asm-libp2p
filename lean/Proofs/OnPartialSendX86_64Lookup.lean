import Proofs.OnPartialSendX86_64Start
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


theorem lookupPeer (e : Boundary r b s q) (d : Live s t (b+32)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) :
    ∃ u, Part r b s q (lookupPath) t u ∧ Live s u (if q.peers.count ≤ index q then b+264 else b+63) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = q.handle ∧ u.regs.rdx = peer q := by
  have regs := d.regs
  unfold Kept at regs
  have cn : (word q.peers.count).toNat = q.peers.count :=
    Nat.mod_eq_of_lt (by have := e.valid.peers.countLimit; omega)
  have pi := peerNat q
  simp [peer] at pi
  have ct := (readFixed e 1336 (by have := e.valid.key.header; omega) (stagedAll s)).trans e.fields.count
  have im := localImage e (stagedAll s)
  have hr := e.handleR
  have cr := e.countR
  have hv : read (staged s) (arg s+272) = q.handle := by
    refine Eq.trans ((stagedAll s).read ?_) e.fields.handle
    exact fun _ a g => (e.separate _ (.inl (.inl g))).2.1 (sub 272 (by decide) a)
  have ca : canonical (b+264#64) = true := e.cQuit

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at ct hr cr hv pi cn im p src ca
  let path := lookupPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.peers.count ≤ index q then b+264 else b+63) ∧ (roll t path).mem = staged s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rcx = q.handle ∧ (roll t path).regs.rdx = peer q := by
    by_cases hz : q.peers.count ≤ index q <;> simp [path,lookupPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      ct,hr,cr,hv,pi,Nat.mod_eq_of_lt cn,im,p,src,ca,peer,hz,HeapAlloc.X86_64.geFlag,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (lookupPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnPartialSend.X86_64
