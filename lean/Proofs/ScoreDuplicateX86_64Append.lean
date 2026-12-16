import Proofs.ScoreDuplicateX86_64Insert
namespace Libp2p.ScoreDuplicate.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem truncatePeer (n : Nat) :
    (word n &&& 65535#64) = (BitVec.ofNat 16 n).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.toNat_setWidth]
  rw [show 65535 = 2^16-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem appendSlot (e : Boundary r b s q) (d : Live s t (b+180)) (mem : t.mem = saved s) (r3 : t.regs.rcx = seenAddr (ptr s) q) (r5 : t.regs.r8 = word q.peer) (r6 : t.regs.r9 = packed q) (r7 : t.regs.rax = count q) (free : q.entries.length < 12) :
    ∃ u, Part r b s q (appendPath) t u ∧ Live s u (b+208) ∧ u.mem = appendPeer write half (ptr s) q (saved s) := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have im1 := loaded e (allChanges (putPeer s e.valid free))
  have inc := increment q
  have gp := e.slotW free
  have gh := e.headerW
  unfold withPeer half slot at im1
  unfold slot at gp

  simp [BitVec.add_assoc,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at r3 r5 r6 r7 im im1 inc gp gh
  let path := appendPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+208) ∧ (roll t path).mem = appendPeer write half (ptr s) q (saved s) := by
    simp [path,appendPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      r3,r5,r6,r7,im,im1,inc,gp,gh,appendPeer,half,slot,BitVec.add_comm _ (seenAddr s.regs.rdi q),show (BitVec.ofNat 64 q.peer &&& 65535#64) = _ from truncatePeer q.peer,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (appendPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.ScoreDuplicate.X86_64
