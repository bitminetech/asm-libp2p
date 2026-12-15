import Proofs.OnTopicParamsScanX86_64Call
import Proofs.OnTopicParamsX86_64Walk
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


def Handoff (b : Word) (s : Cpu) (q : Request) (t : Cpu) :=
  Frame b s t (search q) ∧ t.mem = s.mem ∧
  (search q = sentinel → t.regs.r8 = record s.regs.rdi q q.entries.length ∧
    t.regs.r9 = word q.entries.length) ∧
  (search q ≠ sentinel → (search q).toNat < q.entries.length ∧
    t.regs.r8 = record s.regs.rdi q (search q).toNat)

theorem handoff (e : Boundary r b s q) :
    ∃ t, TopicGet.Scan.X86_64.Segment r (b-95) (ret s) s (searchEvents b s q) t ∧ Handoff b s q t := by
  obtain ⟨loc,found,tr⟩ := OnTopicParamsSearch.X86_64.search_execution e.scan
  have run := loc.segment e.scan.code e.scan.externalReturn
  rw [tr] at run
  refine ⟨_,run,⟨?_,found.live,loc.preserved,found.src,found.out,found.valueAt,found.stack⟩,
    found.mem,found.absent,found.present⟩
  rw [found.pc]
  bv_omega

theorem hit (e : Boundary r b s q) (start : Handoff b s q t)
    (test : search q ≠ sentinel) :
    ∃ u, Segment r b t (testTrace b) u ∧ Frame (b+102) s u (search q) ∧ u.mem = s.mem ∧
      (search q).toNat < q.entries.length ∧ u.regs.r8 = record s.regs.rdi q (search q).toNat := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩,mem,_,present⟩ := start
  obtain ⟨hi,addr⟩ := present test
  have im := loaded e (initial s q)
  have c102 : canonical (b+102#64) = true := e.branch102
  let xs : List (Fin 35) := [0, 1]
  have check : Located b t xs ∧ trace t xs = testTrace b ∧
      Frame (b+102) s (roll t xs) (search q) ∧ (roll t xs).mem = s.mem ∧
      (search q).toNat < q.entries.length ∧ (roll t xs).regs.r8 = record s.regs.rdi q (search q).toNat := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack mem im test addr c102
    unfold Kept at kept
    simp [Frame,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 19#64 = 19#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,mem,im,test,addr,hi,c102,testTrace,missTrace]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [testTrace,permits]
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

theorem restart (e : Boundary r b s q) (start : Handoff b s q t)
    (test : search q = sentinel) :
    ∃ u, Segment r b t (testTrace b ++ missTrace b) u ∧ Cursor (b+18) s q 0 u := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩,mem,absent,_⟩ := start
  have im := loaded e (initial s q)
  obtain ⟨ptrAt,total⟩ := absent test
  have zero : word 0 = 0#64 := rfl
  have reset := rewind s.regs.rdi q
  have c96 : canonical (b+96#64) = true := e.branch96
  let xs : List (Fin 35) := [0, 1, 2, 3, 4]
  have check : Located b t xs ∧ trace t xs = testTrace b ++ missTrace b ∧
      Cursor (b+18) s q 0 (roll t xs) := by
    simp [ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack mem im test ptrAt total zero reset c96
    unfold Kept at kept
    simp [Frame,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 19#64 = 19#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,mem,im,test,ptrAt,total,zero,reset,c96,testTrace,missTrace]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [testTrace,missTrace,permits]
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩


end Libp2p.OnTopicParams.X86_64
