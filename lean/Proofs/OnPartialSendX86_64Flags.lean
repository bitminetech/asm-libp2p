import Proofs.OnPartialSendX86_64Check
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


theorem checkFlags (e : Boundary r b s q) (d : Live s t (b+107)) (mem : t.mem = staged s) (range : index q < q.peers.count) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.regs.rdx = peer q)
    (slot : t.regs.rax = slotOffset q) (addr : t.regs.r9 = peerAddr (ptr s) q) :
    ∃ u, Part r b s q (flagsPath) t u ∧ Live s u (if q.flags &&& 64 = 0 then b+264 else b+121) ∧ u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = peer q ∧ u.regs.rax = slotOffset q := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (stagedAll s)
  have gr := (e.capsR range)
  have flag : read (staged s) (peerAddr (ptr s) q+72) = q.flags := by
    have within : row q + 72 + 8 ≤ q.key.extent := by
      have room := e.valid.peers.inState
      unfold row Peer.stride
      unfold Peer.stride at room
      omega
    refine Eq.trans ?_ (e.fields.capability range)
    rw [rowAddr,show ptr s + word (row q) + 72 = ptr s + word (row q + 72) by rw [word,BitVec.ofNat_add,← BitVec.add_assoc]; rfl]
    exact readFixed e _ within (stagedAll s)
  have ca : canonical (b+264#64) = true := e.cQuit

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at p src ix addr slot im flag gr ca
  let path := flagsPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.flags &&& 64 = 0 then b+264 else b+121) ∧ (roll t path).mem = staged s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = peer q ∧ (roll t path).regs.rax = slotOffset q := by
    by_cases hz : q.flags &&& 64#64 = 0#64 <;> simp [path,flagsPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      p,src,ix,addr,slot,im,flag,gr,ca,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (flagsPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnPartialSend.X86_64
