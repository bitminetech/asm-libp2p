import Proofs.IdxDelX86_64Hash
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



theorem start (e : Boundary r b s q) :
    ∃ u, Segment r b s (startTrace b s.regs.rsi) u ∧ HashStart s q (word q.slots) (s.regs.rcx) q.target u b ∧ u.mem = s.mem := by
  obtain ⟨d0,d1,d2,_⟩ := e.data
  simp at d1
  let xs : List (Fin 64) := [0, 1]
  have check : Located b s xs ∧ trace s xs = startTrace b s.regs.rsi ∧
      HashStart s q (word q.slots) (s.regs.rcx) q.target (roll s xs) b ∧ (roll s xs).mem = s.mem := by
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),HashStart,startTrace,d0,d1,e.codeImage,e.entry,e.live]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    simp [startTrace,permits]
    constructor
    · simpa [word] using e.header 0 (by decide)
    · simpa [word] using e.header 1 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem foundHome (e : Boundary r b s q) {x : Entry} {j acc : Word} {origin : Nat}
    (inv : Reducing s q (word q.slots) j x acc origin 0 t b) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (foundHomeTrace b s.regs.rsi) u ∧ Frame (b+112) s q (word q.slots) (word origin) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,res,count,accum⟩ := inv
  have im := loaded e st
  simp at pc
  have slots := slotsAt e st
  let xs : List (Fin 64) := [27, 28, 29]
  have check : Located b t xs ∧ trace t xs = foundHomeTrace b s.regs.rsi ∧
      Frame (b+112) s q (word q.slots) (word origin) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,res,slots,foundHomeTrace]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [foundHomeTrace,permits]
    simpa [word] using e.header 0 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem checkHole (e : Boundary r b s q) {x : Entry} {h j acc : Word} {origin : Nat} (ne : h ≠ word q.slots)
    (inv : Reducing s q h j x acc origin 0 t b) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (checkTrace b s.regs.rsi) u ∧ Frame (b+150) s q h j u ∧ u.regs.r9 = word origin ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,res,count,accum⟩ := inv
  have im := loaded e st
  simp at pc
  have slots := slotsAt e st
  have ok : canonical (b+150#64) = true := e.branch 150 (by decide)
  let xs : List (Fin 64) := [27, 28]
  have check : Located b t xs ∧ trace t xs = checkTrace b s.regs.rsi ∧
      Frame (b+150) s q h j (roll t xs) ∧ (roll t xs).regs.r9 = word origin ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,res,slots,checkTrace,ne,ok]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [checkTrace,permits]
    simpa [word] using e.header 0 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

end Libp2p.IdxDel.X86_64
