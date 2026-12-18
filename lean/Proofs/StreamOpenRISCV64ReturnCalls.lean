import Proofs.StreamOpenRISCV64Child
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem callAlloc (e : Boundary c p s) (st : Stable p s t)
    (h : allocArgs c p s t) :
    ∃ v, Piece c p t v .alloc ∧ Stable p s v ∧ v.regs.get? .PC = some (c.base+100) ∧
      v.regs.get? .x2 = some c.frame ∧ v.regs.get? .x10 = some 0#64 ∧
      Delta p c.rest t v ∧ v.mem = (allocated c p s).mem ∧ StreamNew.Outcome (create c.q) := by
  have en := e.allocEntry t st h
  obtain ⟨v,run,ok,extra,mem⟩ := StreamNew.RISCV64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi,pc,sp,_⟩ := StreamNew.RISCV64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := StreamNew.RISCV64.equal.memorySafety _ _ _ en
  have piece : Piece c p t v .alloc := ⟨en,run⟩
  have px : Piece c p t x .alloc := ⟨en,runx⟩
  have py : Piece c p t y .alloc := ⟨en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  have stable : Stable p t v :=
    ⟨fun r hr => abi.registers r (by cases r <;> first | rfl | contradiction),
      abi.tags,abi.effects,abi.cycles,abi.choices,abi.ordinary⟩
  have delta : Delta p c.alloc.owned t v := foot
  have m : v.mem = (StreamNew.RISCV64.result c.alloc p t).mem := mem
  refine ⟨v,piece,st.trans stable,pc,sp,ok,delta.widen (e.allocSpace),?_,extra⟩
  exact m.trans (allocEq c.alloc p h.2.2)

theorem callGreet (e : Boundary c p s) (test : slot c.q ≠ 0) (st : Stable p s t)
    (h : greetArgs c p s t) :
    ∃ v, Piece c p t v .greet ∧ Stable p s v ∧ v.regs.get? .PC = some (c.base+188) ∧
      v.regs.get? .x2 = some c.frame ∧ v.regs.get? .x10 = some (StreamMsOut.status (hello c.q)) ∧
      Delta p c.edits t v ∧ v.mem = (offerMem c p s).mem ∧ StreamMsOut.Correct (hello c.q) := by
  have en := e.greetEntry test t st h
  obtain ⟨v,run,ok,extra,mem⟩ := StreamMsOut.RISCV64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi,pc,sp,_⟩ := StreamMsOut.RISCV64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := StreamMsOut.RISCV64.equal.memorySafety _ _ _ en
  have piece : Piece c p t v .greet := ⟨en,run⟩
  have px : Piece c p t x .greet := ⟨en,runx⟩
  have py : Piece c p t y .greet := ⟨en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  have stable : Stable p t v :=
    ⟨fun r hr => abi.registers r (by cases r <;> first | rfl | contradiction),
      abi.tags,abi.effects,abi.cycles,abi.choices,abi.ordinary⟩
  have delta : Delta p c.greet.owned t v := foot
  have m : v.mem = (StreamMsOut.RISCV64.result c.greet p t).mem := mem
  refine ⟨v,piece,st.trans stable,pc,sp.trans h.1.2.2.1,ok,delta.widen (e.greetSpace test),?_,extra⟩
  exact m.trans (StreamPropose.RISCV64.gossipResult c.greet p en.valid h.2.2)

theorem callOffer (e : Boundary c p s) (test : ready c.q) (st : Stable p s t)
    (h : offerArgs c p s t) :
    ∃ v, Piece c p t v .offer ∧ Stable p s v ∧ v.regs.get? .PC = some (c.base+204) ∧
      v.regs.get? .x2 = some c.frame ∧ v.regs.get? .x10 = some (StreamPropose.status c.q.offer) ∧
      Delta p c.edits t v ∧ v.mem = (offered c p s).mem ∧ StreamPropose.Correct c.q.offer := by
  have en := e.offerEntry test t st h
  obtain ⟨v,run,ok,extra,mem⟩ := StreamPropose.RISCV64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi,pc,sp,_⟩ := StreamPropose.RISCV64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := StreamPropose.RISCV64.equal.memorySafety _ _ _ en
  have piece : Piece c p t v .offer := ⟨en,run⟩
  have px : Piece c p t x .offer := ⟨en,runx⟩
  have py : Piece c p t y .offer := ⟨en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  have stable : Stable p t v :=
    ⟨fun r hr => abi.registers r (by cases r <;> first | rfl | contradiction),
      abi.tags,abi.effects,abi.cycles,abi.choices,abi.ordinary⟩
  have delta : Delta p c.offer.owned t v := foot
  have m : v.mem = (StreamPropose.RISCV64.result c.offer p t).mem := mem
  refine ⟨v,piece,st.trans stable,pc,sp.trans h.1.2.2.1,ok,delta.widen (e.offerSpace test),?_,extra⟩
  exact m.trans (offerEq c.offer p en.valid h.2)

theorem callDispose (e : Boundary c p s) (test : release c.q) (st : Stable p s t)
    (h : disposeArgs c p s t) :
    ∃ v, Piece c p t v .dispose ∧ Stable p s v ∧ v.regs.get? .PC = some (c.base+400) ∧
      v.regs.get? .x2 = some c.frame ∧ v.regs.get? .x10 = some 0#64 ∧
      Delta p c.edits t v ∧ v.mem = (StreamFree.RISCV64.result c.dispose p (disposeMem c p s)).mem := by
  have en := e.disposeEntry test t st h
  obtain ⟨v,run,ok,mem⟩ := StreamFree.RISCV64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi,pc,sp,_⟩ := StreamFree.RISCV64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := StreamFree.RISCV64.equal.memorySafety _ _ _ en
  have piece : Piece c p t v .dispose := ⟨en,run⟩
  have px : Piece c p t x .dispose := ⟨en,runx⟩
  have py : Piece c p t y .dispose := ⟨en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  have stable : Stable p t v :=
    ⟨fun r hr => abi.registers r (by cases r <;> first | rfl | contradiction),
      abi.tags,abi.effects,abi.cycles,abi.choices,abi.ordinary⟩
  have delta : Delta p c.dispose.owned t v := foot
  have m : v.mem = (StreamFree.RISCV64.result c.dispose p t).mem := mem
  refine ⟨v,piece,st.trans stable,pc,sp,ok,delta.widen (e.disposeSpace test),?_⟩
  exact m.trans (disposeEq c.dispose p h.2)

theorem callDrop (e : Boundary c p s) (test : slot c.q = 0) (st : Stable p s t)
    (h : dropArgs c p s t) :
    ∃ v, Piece c p t v .drop ∧ Stable p s v ∧ v.regs.get? .PC = some (c.base+420) ∧
      v.regs.get? .x2 = some c.frame ∧ v.regs.get? .x10 = some 0#64 ∧
      Delta p c.edits t v ∧ v.mem = (HeapFree.RISCV64.result c.drop p (dropMem c p s)).mem ∧ HeapFree.Outcome c.q.unused := by
  have en := e.dropEntry test t st h
  obtain ⟨v,run,ok,extra,mem⟩ := HeapFree.RISCV64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi,pc,sp,_⟩ := HeapFree.RISCV64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := HeapFree.RISCV64.equal.memorySafety _ _ _ en
  have piece : Piece c p t v .drop := ⟨en,run⟩
  have px : Piece c p t x .drop := ⟨en,runx⟩
  have py : Piece c p t y .drop := ⟨en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  have stable : Stable p t v :=
    ⟨fun r hr => abi.registers r (by cases r <;> first | rfl | contradiction),
      abi.tags,abi.effects,abi.cycles,abi.choices,abi.ordinary⟩
  have delta : Delta p c.drop.owned t v := foot
  have m : v.mem = (HeapFree.RISCV64.result c.drop p t).mem := mem
  refine ⟨v,piece,st.trans stable,pc,sp,ok,delta.widen (e.dropSpace test),?_,extra⟩
  exact m.trans (HeapFree.RISCV64.sameWrites p c.state h.2 (HeapFree.reference c.q.unused))

end Libp2p.StreamOpen.RISCV64
