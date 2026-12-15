import Proofs.IdxDelX86_64Probe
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



theorem rehash (e : Boundary r b s q) {x : Entry} {h j : Word} (ne : h ≠ word q.slots)
    (inv : Frame (b+121) s q h j t ∧ t.regs.r9 = word (x.index+1)) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (occupiedTrace b s.regs.rsi) u ∧ HashStart s q h j x u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,num⟩ := inv
  have im := loaded e st
  have slots := slotsAt e st
  have ok : canonical (b+7#64) = true := e.branch 7 (by decide)
  have down : word (x.index+1) - 1#64 = word x.index := by
    rw [word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  let xs : List (Fin 64) := [33, 34, 35]
  have check : Located b t xs ∧ trace t xs = occupiedTrace b s.regs.rsi ∧
      HashStart s q h j x (roll t xs) b ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,num,slots,occupiedTrace,HashStart,down,ne,ok]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [occupiedTrace,permits]
    simpa [word] using e.header 0 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem search (e : Boundary r b s q) {x : Entry} {h j : Word} (eq : h = word q.slots)
    (inv : Frame (b+121) s q h j t ∧ t.regs.r9 = word (x.index+1)) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (occupiedTrace b s.regs.rsi) u ∧ Frame (b+129) s q h j u ∧ u.regs.r9 = word x.index ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,num⟩ := inv
  have im := loaded e st
  have slots := slotsAt e st
  have down : word (x.index+1) - 1#64 = word x.index := by
    rw [word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  let xs : List (Fin 64) := [33, 34, 35]
  have check : Located b t xs ∧ trace t xs = occupiedTrace b s.regs.rsi ∧
      Frame (b+129) s q h j (roll t xs) ∧ (roll t xs).regs.r9 = word x.index ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,num,slots,occupiedTrace,HashStart,down,eq]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [occupiedTrace,permits]
    simpa [word] using e.header 0 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem hit (e : Boundary r b s q) {x : Entry} {h j : Word} (_hx : x ∈ q.target :: q.entries)
    (test : x.index = q.target.index)
    (inv : Frame (b+129) s q h j t ∧ t.regs.r9 = word x.index) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (matchTrace b s.regs.rsi) u ∧ Frame (b+135) s q h j u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,num⟩ := inv
  have im := loaded e st

  have target : t.mem.readSize .q (s.regs.rsi+8) = word q.target.index :=
    (headerKept e st 1 (by decide)).trans e.data.2.1
  simp at target
  let xs : List (Fin 64) := [36, 37]
  have check : Located b t xs ∧ trace t xs = matchTrace b s.regs.rsi ∧
      Frame (b+135) s q h j (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,num,target,matchTrace,test]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [matchTrace,permits]
    simpa [word] using e.header 1 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem miss (e : Boundary r b s q) {x : Entry} {h j : Word} (hx : x ∈ q.target :: q.entries)
    (test : x.index ≠ q.target.index)
    (inv : Frame (b+129) s q h j t ∧ t.regs.r9 = word x.index) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (matchTrace b s.regs.rsi) u ∧ Frame (b+138) s q h j u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,stack,hole,cur⟩,num⟩ := inv
  have im := loaded e st

  have target : t.mem.readSize .q (s.regs.rsi+8) = word q.target.index :=
    (headerKept e st 1 (by decide)).trans e.data.2.1
  simp at target
  have ok : canonical (b+138#64) = true := e.branch 138 (by decide)

  have lim := e.valid.upper
  have hi := (e.valid.bounds x hx).1
  have ht := (e.valid.bounds q.target (by simp)).1
  have ne : word x.index ≠ word q.target.index := fun eq =>
    test ((word_eq (by omega) (by omega)).mp eq)
  let xs : List (Fin 64) := [36, 37]
  have check : Located b t xs ∧ trace t xs = matchTrace b s.regs.rsi ∧
      Frame (b+138) s q h j (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,num,target,matchTrace,ne,ok]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [matchTrace,permits]
    simpa [word] using e.header 1 (by decide)
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem beginRepair (e : Boundary r b s q) {h j : Word}
    (inv : Frame (b+135) s q h j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (beginTrace b) u ∧ Frame (b+138) s q j j u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  let xs : List (Fin 64) := [38]
  have check : Located b t xs ∧ trace t xs = beginTrace b ∧
      Frame (b+138) s q j j (roll t xs) ∧ (roll t xs).mem = t.mem := by
    all_goals unfold Kept at kept
    all_goals simp [Frame,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,effect,effectWith,
      load,cmp,zero,shiftRight,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),pc,live,kept,idx,key,table,stack,hole,cur,im,beginTrace]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [beginTrace,permits]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

end Libp2p.IdxDel.X86_64
