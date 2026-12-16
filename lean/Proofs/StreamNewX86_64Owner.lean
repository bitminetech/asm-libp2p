import Proofs.StreamNewX86_64Select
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

theorem extract_value (input : Word) :
    (input >>> 5) &&& 0xffffffff#64 = (input.extractLsb' 5 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show 0xffffffff#64 = (BitVec.allOnes 32).setWidth 64 from rfl]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases small : i < 32 <;> simp [small]

def ownerPath : List (Fin 69) := [22,23,24,25,26,27,28,29,30,31,32,33]

theorem owner (e : Boundary r b s q) (d : Live s t (b+105))
    (mem : t.mem = checked b s q) (args : Args s t q) :
    ∃ u, Part r b s q (ownerPath) t u ∧ Live s u (b+156) ∧ u.mem = checked b s q ∧
      u.regs.rdi = ptr s ∧ u.regs.rsi = arg s ∧ u.regs.rax = slot q ∧
      u.regs.rdx = ptr s+slot q ∧ u.regs.r8 = ptr s+conn q ∧ u.regs.rcx = word q.owner := by
  have regs := d.regs
  unfold Kept at regs
  unfold Args at args
  have st := slotRest e.valid b s
  have im := loaded e (allChanges st)
  have x := keep0 e st
  have y := keep8 e st
  have arg0 := readArg e st 0 (by decide)
  simp [word,e.fields.connection] at arg0
  have hi : 1296+8 ≤ q.streams.offset := by have := ownerRange e.valid; omega
  have base := (slotFixed e 1296 hi).trans e.fields.base
  have sr := (e.stateRights 1296 (fixed e.valid hi)).1
  have idx := ownerIndex e.valid
  have mask : word q.owner &&& 0xffffffff#64 = word q.owner := by
    rw [← idx, ← extract_value, BitVec.and_assoc]
    rfl
  have g0 := (e.stack 0 (by decide)).1
  have g1 := (e.stack 8 (by decide)).1
  have g2 := e.flagsR
  have g3 := sr
  have rev := BitVec.add_comm (slot q) (ptr s)
  have rev2 := BitVec.add_comm (conn q) (ptr s)
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at args im x y arg0 base g0 g1 g2 g3 mask idx rev rev2
  let path := ownerPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+156) ∧ (roll t path).mem = checked b s q ∧
      (roll t path).regs.rdi = ptr s ∧ (roll t path).regs.rsi = arg s ∧ (roll t path).regs.rax = slot q ∧
      (roll t path).regs.rdx = ptr s+slot q ∧ (roll t path).regs.r8 = ptr s+conn q ∧ (roll t path).regs.rcx = word q.owner := by
    simp [path,ownerPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      args,im,x,y,arg0,base,g0,g1,g2,g3,mask,idx,rev,rev2,Handle.X86_64.shift,ShellSize.X86_64.multiplied,Slot.X86_64.advanced,Value.trunc,show Size.d.mask = 0xffffffff#64 from rfl,BitVec.and_assoc,extract_value,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (ownerPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.StreamNew.X86_64
