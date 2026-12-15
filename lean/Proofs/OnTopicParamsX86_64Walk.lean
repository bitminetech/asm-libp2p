import Proofs.OnTopicParamsX86_64Loop
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.OnTopicParams.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem exhausted (e : Boundary r b s q) {i : Nat} (cur : Cursor (b+18) s q i t)
    (last : i = q.entries.length) :
    ∃ u, Segment r b t (limitTrace b ++ fullTrace b) u ∧
    Frame (b+96) s u sentinel ∧ u.mem = s.mem := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩,_,total,mem⟩ := cur
  subst i
  have im := loaded e (initial s q)
  have c43 : canonical (b+43#64) = true := e.branch43
  have c96 : canonical (b+96#64) = true := e.branch96
  let xs : List (Fin 35) := [5, 6, 13, 14]
  have check : Located b t xs ∧ trace t xs = limitTrace b ++ fullTrace b ∧
      Frame (b+96) s (roll t xs) sentinel ∧ (roll t xs).mem = s.mem := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack total mem im c43 c96
    unfold Kept at kept
    simp [Frame,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,total,mem,im,c43,c96,limitTrace,fullTrace]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [limitTrace,fullTrace,permits]
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

theorem vacant (e : Boundary r b s q) {i : Nat} (cur : Cursor (b+18) s q i t)
    (hi : i < q.entries.length) (flag : s.mem.readSize .q (record s.regs.rdi q i) = 0) :
    ∃ u, Segment r b t (limitTrace b ++ probeTrace b (record s.regs.rdi q i)) u ∧ Cursor (b+52) s q i u := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩,ptrAt,total,mem⟩ := cur
  have im := loaded e (initial s q)
  have grant := (e.scan.row i hi).2.1
  have neq : word i ≠ word q.entries.length :=
    mt (TopicFind.eq_word (Nat.le_trans (Nat.le_of_lt hi) e.scan.valid.limit) e.scan.valid.limit).mp (Nat.ne_of_lt hi)
  have next : record s.regs.rdi q i + 456 = record s.regs.rdi q (i+1) := (TopicFind.record_next _ _ _).symm
  have inc : word i + 1 = word (i+1) := (BitVec.ofNat_add i 1).symm
  have c52 : canonical (b+52#64) = true := e.branch52
  have c18 : canonical (b+18#64) = true := e.branch18
  let xs : List (Fin 35) := [5, 6, 7, 8, 9]
  have check : Located b t xs ∧ trace t xs = limitTrace b ++ probeTrace b (record s.regs.rdi q i) ∧
      Cursor (b+52) s q i (roll t xs) := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack ptrAt total mem im flag grant neq next inc c52 c18
    unfold Kept at kept
    simp [Frame,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,ptrAt,total,mem,im,flag,grant,neq,next,inc,c52,c18,limitTrace,probeTrace,advanceTrace]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [limitTrace,probeTrace,permits]
    exact (e.scan.row i hi).2.1
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

theorem advance (e : Boundary r b s q) {i : Nat} (cur : Cursor (b+18) s q i t)
    (hi : i < q.entries.length) (flag : s.mem.readSize .q (record s.regs.rdi q i) = 1) :
    ∃ u, Segment r b t (limitTrace b ++ probeTrace b (record s.regs.rdi q i) ++ advanceTrace b) u ∧ Cursor (b+18) s q (i+1) u := by
  have original := cur
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩,ptrAt,total,mem⟩ := cur
  have im := loaded e (initial s q)
  have grant := (e.scan.row i hi).2.1
  have neq : word i ≠ word q.entries.length :=
    mt (TopicFind.eq_word (Nat.le_trans (Nat.le_of_lt hi) e.scan.valid.limit) e.scan.valid.limit).mp (Nat.ne_of_lt hi)
  have next : record s.regs.rdi q i + 456 = record s.regs.rdi q (i+1) := (TopicFind.record_next _ _ _).symm
  have inc : word i + 1 = word (i+1) := (BitVec.ofNat_add i 1).symm
  have c52 : canonical (b+52#64) = true := e.branch52
  have c18 : canonical (b+18#64) = true := e.branch18
  let xs : List (Fin 35) := [5, 6, 7, 8, 9, 10, 11, 12]
  have check : Located b t xs ∧ trace t xs = limitTrace b ++ probeTrace b (record s.regs.rdi q i) ++ advanceTrace b := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack ptrAt total mem im flag grant neq next inc c52 c18
    unfold Kept at kept
    simp [Frame,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,ptrAt,total,mem,im,flag,grant,neq,next,inc,c52,c18,limitTrace,probeTrace,advanceTrace]
  obtain ⟨loc,tr⟩ := check
  have go (first : Val) (backEq : 43#64 + first = 18#64) :
      Cursor (b+18) s q (i+1) (dyn first backDelta t xs) := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack ptrAt total mem im flag grant neq next inc c52 c18
    unfold Kept at kept
    simp [Frame,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,ptrAt,total,mem,im,flag,grant,neq,next,inc,c52,c18,backEq]
  have ready : Cursor (b+18) s q (i+1) (roll t xs) := by
    rw [staticRoll]
    exact go firstBack (by decide +kernel)
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [limitTrace,probeTrace,advanceTrace,permits]
    exact (e.scan.row i hi).2.1
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩


end Libp2p.OnTopicParams.X86_64
