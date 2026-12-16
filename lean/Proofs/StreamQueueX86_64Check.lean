import Proofs.StreamQueueX86_64Saved
namespace Libp2p.StreamQueue.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def Ready (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+56 ∧ t.mem = postAlloc b s q ∧
  ptr t = ptr s ∧ arg t = arg s ∧ src t = src s ∧ t.regs.r8 = q.offset

theorem ready (e : Boundary r b s q) (nz : q.offset ≠ 0)
    (h : AfterAlloc b s t q) :
    ∃ u, Segment r b t (checkTrace b s) u ∧ Ready b s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,mem⟩ := h
  have st := allocStable e.valid b s
  have im := loaded e (widenBefore st)
  obtain ⟨v0,v1,v2⟩ := stackWords e
  have val := offsetRead e
  change q.offset ≠ 0#64 at nz
  have fail := e.failurePC
  simp [ptr,arg,src,BitVec.add_assoc] at v0 v1 v2 val fail
  let xs : List (Fin 41) := [8, 9, 10, 11, 12, 13]
  have check : Located b t xs ∧ trace t xs = checkTrace b s ∧
      Ready b s (roll t xs) q := by
    simp [Fixed,Kept,xs,roll,trace,Located,effect,load,store,plus,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,writeWord,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,OnStreamClose.X86_64.neFlag,
      ptr,arg,src,live,pc,sp,im,
      Ready,checkTrace,failTrace,mem,v0,v1,v2,val,nz,fail,show Value.trunc .d 1#64 = 1#64 by rfl]
    exact kept
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    have rd0 : r.read (frame s+32) 8 := by
      simpa [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using (e.stack 5 (by decide)).1
    have rd1 : r.read (frame s+40) 8 := by
      simpa [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using (e.stack 6 (by decide)).1
    have rd2 : r.read (frame s+48) 8 := by
      simpa [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using (e.stack 7 (by decide)).1
    simp [checkTrace,failTrace,permits,rd0,rd1,rd2,e.offsetR]
    exact ⟨rd0,rd1,rd2⟩
  have run := loc.run e.code grant
  rw [tr] at run
  exact ⟨_,run,ready⟩

theorem failed (e : Boundary r b s q) (len : q.count ≠ 0) (zero : q.offset = 0)
    (h : AfterAlloc b s t q) :
    ∃ u, Segment r b t ((checkTrace b s ++ failTrace b)) u ∧ Resume b s u q := by
  obtain ⟨⟨live,kept⟩,sp,pc,mem⟩ := h
  have st := allocStable e.valid b s
  have im := loaded e (widenBefore st)
  obtain ⟨v0,v1,v2⟩ := stackWords e
  have val := offsetRead e
  change q.offset = 0#64 at zero
  have fail := e.failurePC
  simp [ptr,arg,src,BitVec.add_assoc] at v0 v1 v2 val fail
  let xs : List (Fin 41) := [8, 9, 10, 11, 12, 13, 38]
  have check : Located b t xs ∧ trace t xs = (checkTrace b s ++ failTrace b) ∧
      Fixed s (roll t xs) ∧ (roll t xs).regs.rsp = frame s ∧ (roll t xs).rip = b+143 ∧ (roll t xs).regs.rax = 1 ∧ (roll t xs).mem = postAlloc b s q := by
    simp [Fixed,Kept,xs,roll,trace,Located,effect,load,store,plus,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,writeWord,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,OnStreamClose.X86_64.neFlag,
      ptr,arg,src,live,pc,sp,im,
      Ready,checkTrace,failTrace,mem,v0,v1,v2,val,zero,fail,show Value.trunc .d 1#64 = 1#64 by rfl]
    exact kept
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    have rd0 : r.read (frame s+32) 8 := by
      simpa [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using (e.stack 5 (by decide)).1
    have rd1 : r.read (frame s+40) 8 := by
      simpa [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using (e.stack 6 (by decide)).1
    have rd2 : r.read (frame s+48) 8 := by
      simpa [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using (e.stack 7 (by decide)).1
    simp [checkTrace,failTrace,permits,rd0,rd1,rd2,e.offsetR]
    exact ⟨rd0,rd1,rd2⟩
  have run := loc.run e.code grant
  rw [tr] at run
  obtain ⟨fix,stack,next,one,m⟩ := ready
  refine ⟨_,run,fix,stack,next,by simpa [status,len,zero] using one,?_⟩
  rw [m,result,if_neg len,reference,if_neg len]
  dsimp only
  change q.offset = 0 at zero
  rw [if_pos zero]
  exact ⟨rfl,widenBefore st⟩


end Libp2p.StreamQueue.X86_64
