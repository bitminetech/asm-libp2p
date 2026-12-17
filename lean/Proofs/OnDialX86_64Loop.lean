import Proofs.OnDialX86_64Small
import Proofs.HeapAllocX86_64Start
import Proofs.OnDialX86_64Copy
namespace Libp2p.OnDial.X86_64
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




def stopPath : List (Fin 90) := [46,47]

theorem stopLoop (e : Boundary r b s q) (d : Live s t (b+200)) (mem : t.mem = m)
    (h : Stable (Rest s q) (ins s) m) (r0 : t.regs.rdi = ptr s) (r1 : t.regs.rsi = arg s) (r2 : t.regs.rdx = out s) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r6 : t.regs.r10 = word (room q)) (rowPtr : t.regs.rcx = row (ptr s) q) (count : t.regs.rax = 0) :
    ∃ u, Part r b s q (stopPath) t u ∧ Live s u (b+222) ∧ u.mem = m ∧ u.regs.rdi = ptr s ∧ u.regs.rsi = arg s ∧ u.regs.rdx = out s ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r10 = word (room q) ∧ u.regs.rcx = row (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges h)
  have ca : canonical (b+222#64) = true := e.cCheck

  simp [row,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r1 r2 r4 r5 r6 rowPtr count ca
  let path := stopPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+222) ∧ (roll t path).mem = m ∧ (roll t path).regs.rdi = ptr s ∧ (roll t path).regs.rsi = arg s ∧ (roll t path).regs.rdx = out s ∧ (roll t path).regs.r8 = word q.count ∧ (roll t path).regs.r9 = cursor (out s) q ∧ (roll t path).regs.r10 = word (room q) ∧ (roll t path).regs.rcx = row (ptr s) q := by
    simp [path,stopPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r1,r2,r4,r5,r6,rowPtr,count,ca,row,
      event,eventAt,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part AtIndex
  rw [← show trace t (stopPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem copyOne (e : Boundary r b s q) (d : Live s t (b+200)) (mem : t.mem = m)
    (h : Stable (Rest s q) (ins s) m) (r0 : t.regs.rdi = ptr s) (r1 : t.regs.rsi = arg s) (r2 : t.regs.rdx = out s) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r6 : t.regs.r10 = word (room q)) (rowPtr : t.regs.rcx = row (ptr s) q) (nz : offset q ≠ 0)
    (j : Nat) (hi : j < q.idLen)  (count : t.regs.rax = word (j+1)) :
    ∃ u, AtIndex j r b s q (loopPath) t u ∧ Live s u (b+200) ∧ u.mem = Mem.write m (row (ptr s) q+80+word j) (q.expected j) ∧ u.regs.rdi = ptr s ∧ u.regs.rsi = arg s ∧ u.regs.rdx = out s ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r10 = word (room q) ∧ u.regs.rcx = row (ptr s) q ∧ u.regs.rax = word j := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges h)
  have bound := e.valid.bounded
  have dec : word (j+1) - 1#64 = word j := by
    rw [word,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have ne : word (j+1) ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    change j+1 = 0 at this
    omega
  have saved := writeID e nz h j hi
  have last := loaded e (allChanges saved)
  have locID : Region (arg s) 128 (arg s+64+word j) := by
    refine ⟨64+j,by omega,?_⟩
    simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have idVal := ((allChanges h) _ (fun z => (e.separate _ z).2.1 locID)).trans (e.expected j hi)
  have rd := e.idR j hi
  have wd := e.idW j nz hi
  have ca : canonical (b+200#64) = true := e.cLoop
  have ar : arg s+word j+64 = arg s+64+word j := by bv_omega
  have aw : row (ptr s) q+word j+80 = row (ptr s) q+80+word j := by bv_omega

  simp [row,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r1 r2 r4 r5 r6 rowPtr count idVal rd wd last ca ar aw
  simp only [word] at dec ne
  have lo : ∀ x : BitVec 8, (Value.trunc .d (x.setWidth 64)).setWidth 8 = x := by decide +kernel
  let path := loopPath
  have test : Located b t path ∧
      trace t path = path.map (eventAt b s q j) ∧
      (∀ o ∈ path.map (eventAt b s q j), permits r o) ∧
      Live s (roll t path) (b+200) ∧ (roll t path).mem = Mem.write m (row (ptr s) q+80+word j) (q.expected j) ∧ (roll t path).regs.rdi = ptr s ∧ (roll t path).regs.rsi = arg s ∧ (roll t path).regs.rdx = out s ∧ (roll t path).regs.r8 = word q.count ∧ (roll t path).regs.r9 = cursor (out s) q ∧ (roll t path).regs.r10 = word (room q) ∧ (roll t path).regs.rcx = row (ptr s) q ∧ (roll t path).regs.rax = word j := by
    simp [path,loopPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r1,r2,r4,r5,r6,rowPtr,count,idVal,rd,wd,last,ca,ar,aw,row,dec,ne,BitVec.setWidth_setWidth_of_le,jump22,ar,aw,lo,show b+220#64-20#64 = b+200#64 by bv_omega,
      event,eventAt,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold AtIndex
  rw [← show trace t (loopPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnDial.X86_64
