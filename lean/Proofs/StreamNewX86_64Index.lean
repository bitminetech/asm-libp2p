import Proofs.StreamNewX86_64Populate
namespace Libp2p.StreamNew.X86_64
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

def slotIndexPath : List (Fin 69) := [48,49,50,51,52,53]

theorem slotIndex (e : Boundary r b s q) (d : Live s t (b+235))
    (mem : t.mem = m) (nz : slot q ≠ 0) (ready : Ready s q m)
    (x : t.regs.rdi = ptr s)
    (z : t.regs.rax = slot q)
    (c : t.regs.r8 = ptr s+conn q)
    (v : t.regs.rcx = q.head) :
    ∃ u, Part r b s q (slotIndexPath) t u ∧ Live s u (b+263) ∧ u.mem = m ∧
      u.regs.rdi = ptr s ∧
      u.regs.rax = index q ∧
      u.regs.r8 = ptr s+conn q ∧
      u.regs.rcx = q.head ∧
      u.regs.rsi = word q.streams.offset := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges ready.st)
  have start := ready.start
  have g := (e.stack 24 (by decide)).1
  have idx := streamIndex e.valid nz
  have mask : index q &&& 0xffffffff#64 = index q := by
    rw [← idx, ← extract_value, BitVec.and_assoc]
    rfl
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at x z c v im start g idx mask
  let path := slotIndexPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+263) ∧ (roll t path).mem = m ∧
      (roll t path).regs.rdi = ptr s ∧
      (roll t path).regs.rax = index q ∧
      (roll t path).regs.r8 = ptr s+conn q ∧
      (roll t path).regs.rcx = q.head ∧
      (roll t path).regs.rsi = word q.streams.offset := by
    simp [path,slotIndexPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      x,z,c,v,im,start,g,idx,mask,extract_value,Handle.X86_64.shift,ShellSize.X86_64.multiplied,Slot.X86_64.advanced,Value.trunc,show Size.d.mask = 0xffffffff#64 from rfl,BitVec.and_assoc,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (slotIndexPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.StreamNew.X86_64
