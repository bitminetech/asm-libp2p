import Proofs.IdxDelX86_64Occupied
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem atHole (e : Boundary r b s q) {h j : Word} (test : h ≠ word q.slots)
    (inv : Frame (b+189) s q h j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (endTrace b s.regs.rsi) u ∧ Frame (b+194) s q h j u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have slots := slotsAt e st
  let xs : List (Fin 64) := [59, 60]
  have check : Located b t xs ∧ trace t xs = endTrace b s.regs.rsi ∧
      Frame (b+194) s q h j (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,slots,test,endTrace]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [endTrace,permits]
    simpa [word] using e.header 0 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem absent (e : Boundary r b s q) {h j : Word} (test : h = word q.slots)
    (inv : Frame (b+189) s q h j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (endTrace b s.regs.rsi) u ∧ Frame (b+202) s q h j u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have slots := slotsAt e st
  have ok : canonical (b+202#64) = true := e.branch 202 (by decide)
  let xs : List (Fin 64) := [59, 60]
  have check : Located b t xs ∧ trace t xs = endTrace b s.regs.rsi ∧
      Frame (b+202) s q h j (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,slots,test,endTrace,ok]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [endTrace,permits]
    simpa [word] using e.header 0 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem clear (e : Boundary r b s q) {i : Nat} {j : Word} (hi : i < q.slots)
    (inv : Frame (b+194) s q (word i) j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (clearTrace b (cell s.regs.rdi i)) u ∧ Frame (b+202) s q (word i) j u ∧ u.mem = write t.mem (cell s.regs.rdi i) 0 := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have addr : s.regs.rdi + word i * 4#64 = cell s.regs.rdi i := by rw [cell,index_scale]
  let xs : List (Fin 64) := [61]
  have check : Located b t xs ∧ trace t xs = clearTrace b (cell s.regs.rdi i) ∧
      Frame (b+202) s q (word i) j (roll t xs) ∧ (roll t xs).mem = write t.mem (cell s.regs.rdi i) 0 := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,addr,clearTrace,write]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [clearTrace,permits]
    exact e.writes i hi
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem finish (e : Boundary r b s q) {h j : Word}
    (inv : Frame (b+202) s q h j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (finishTrace b s.regs.rsp) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have retok := returnWord e st
  have canon := e.canonicalRet
  unfold ret at retok canon
  let xs : List (Fin 64) := [62, 63]
  have check : Located b t xs ∧ trace t xs = finishTrace b s.regs.rsp ∧
      Preserved s (roll t xs) ∧ (roll t xs).regs.rax = 0 ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,Preserved,finishTrace,retok,canon]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [finishTrace,permits]
    exact e.readReturn
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

end Libp2p.IdxDel.X86_64
