import Proofs.GSSendPartialX86_64Lengths
import Models.GSSendPartialX86_64Run
import Proofs.GSSendPartialX86_64Init
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




open GSRpc (Encoding steps zeroShift)
theorem beginHeader (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s) t ∧ Counting s.regs.rsi s t (b+23) (eventPtr s) 0 (spills s) := by
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))

  have one := changed (unchanged s.mem (localBytes s)) (slot s) s.regs.rdi
    (fun _ z => stackRange (j:=8) (by decide) (by rw [slotEq] at z;exact z))
  have im0 := loaded e (widen one (fun _ z => .inl z))
  have two := changed one (slot s+8) s.regs.rsi (fun _ z => stackRange (j:=16) (by decide) (by rw [slotEq,BitVec.add_assoc] at z; exact z))
  have im1 := loaded e (widen two (fun _ z => .inl z))
  have g2 := e.eventSlot.2
  have g0 := (e.stack _ (.inr (.inl rfl))).2
  have g1 := (e.stack _ (.inr (.inr rfl))).2
  simp [eventPtr,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot] at im im0 im1 g0 g1 g2
  let path : List (Fin 66) := [0, 1, 2, 3, 4]
  have all : Located b s path ∧ trace s path = initial b s ∧
      (∀ o ∈ initial b s, permits r o) ∧
      Counting s.regs.rsi s (roll s path) (b+23) (eventPtr s) 0 (spills s) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,eventPtr,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      e.codeImage,e.entry,e.live,Kept,initial,Counting,show Value.trunc .d 0#64 = 0#64 from rfl,im,im0,im1,g0,g1,g2]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendPartial.X86_64
