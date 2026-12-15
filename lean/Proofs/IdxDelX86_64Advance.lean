import Proofs.IdxDelX86_64Jumps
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



theorem more (e : Boundary r b s q) {i : Nat} {h : Word} (_hi : i < q.slots) (test : i+1 < q.slots)
    (inv : Frame (b+138) s q h (word i) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (advanceTrace b s.regs.rsi) u ∧ Frame (b+112) s q h (word (i+1)) u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have slots := slotsAt e st
  have ok : canonical (b+112#64) = true := e.branch 112 (by decide)

  have lim := e.valid.upper
  have lt : (word i + 1#64).toNat < (word q.slots).toNat := by
    rw [← show word (i+1) = word i + 1#64 by simp [word,BitVec.ofNat_add]]
    simp [word]
    omega
  have succ : word (i+1) = word i + 1#64 := by simp [word,BitVec.ofNat_add]
  simp [word] at lt
  let xs : List (Fin 64) := [39, 40, 41]
  have check : Located b t xs ∧ trace t xs = advanceTrace b s.regs.rsi ∧
      Frame (b+112) s q h (word (i+1)) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,slots,advanceTrace,lt,succ,ok]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [advanceTrace,permits]
    simpa [word] using e.header 0 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem wrap (e : Boundary r b s q) {i : Nat} {h : Word} (hi : i < q.slots) (test : ¬ i+1 < q.slots)
    (inv : Frame (b+138) s q h (word i) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (advanceTrace b s.regs.rsi) u ∧ Frame (b+146) s q h (word (i+1)) u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have slots := slotsAt e st
  have ok : canonical (b+112#64) = true := e.branch 112 (by decide)

  have lim := e.valid.upper
  have lt : ¬ (word i + 1#64).toNat < (word q.slots).toNat := by
    rw [← show word (i+1) = word i + 1#64 by simp [word,BitVec.ofNat_add]]
    simp [word]
    omega
  have succ : word (i+1) = word i + 1#64 := by simp [word,BitVec.ofNat_add]
  simp [word] at lt
  have no := Nat.not_lt.mpr lt
  let xs : List (Fin 64) := [39, 40, 41]
  have check : Located b t xs ∧ trace t xs = advanceTrace b s.regs.rsi ∧
      Frame (b+146) s q h (word (i+1)) (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,slots,advanceTrace,no,succ,ok]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [advanceTrace,permits]
    simpa [word] using e.header 0 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

def resetTrace (b : Val) : List Observation := [⟨b+146,2,none,none⟩]

theorem reset (e : Boundary r b s q) {h j : Word}
    (inv : Frame (b+146) s q h j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (resetTrace b) u ∧ Frame (b+148) s q h 0 u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  let xs : List (Fin 64) := [42]
  have check : Located b t xs ∧ trace t xs = resetTrace b ∧
      Frame (b+148) s q h 0 (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,resetTrace]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [resetTrace,permits]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem advance (e : Boundary r b s q) {i : Nat} {h : Word}
    (inv : Frame (b+138) s q h (word (pos q i)) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (nextTrace b s.regs.rsi q i) u ∧
      Frame (b+112) s q h (word (pos q (i+1))) u ∧ u.mem = t.mem := by
  rw [nextTrace,pos_next e.valid]
  by_cases lt : pos q i+1 < q.slots
  · rw [if_pos lt,if_pos lt,List.append_nil]
    exact more e (pos_lt e.valid i) lt inv st
  · rw [if_neg lt,if_neg lt]
    obtain ⟨w,path,next,mw⟩ := wrap e (pos_lt e.valid i) lt inv st
    obtain ⟨v,step,after,mv⟩ := reset e next (by rwa [mw])
    obtain ⟨u,jump,last,mu⟩ := jump43 e after (by rwa [mv,mw])
    exact ⟨u,path.append (step.append jump),last,mu.trans (mv.trans mw)⟩

end Libp2p.IdxDel.X86_64
