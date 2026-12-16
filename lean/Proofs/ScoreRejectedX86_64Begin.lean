import Proofs.ScoreRejectedX86_64Memory
namespace Libp2p.ScoreRejected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}

theorem beginHeader (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s) t ∧ AtPC s t (b+8) (spills s) ∧ t.regs.rsi = s.regs.rsi ∧ t.mxcsr = s.mxcsr := by
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  have one := changed (unchanged s.mem (localBytes s)) (slot s) s.regs.rdi
    (fun _ z => stackRange (j:=8) (by decide) (by rw [slotEq] at z;exact z))
  have im0 := loaded e (widen one (fun _ z => .inl z))
  have g0 := (e.stack 8 (by decide)).2
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot] at im im0 g0
  let path : List (Fin 24) := [0,1]
  have all : Located b s path ∧ trace s path = initial b s ∧
      (∀ o ∈ initial b s, permits r o) ∧ AtPC s (roll s path) (b+8) (spills s) ∧ (roll s path).regs.rsi = s.regs.rsi ∧ (roll s path).mxcsr = s.mxcsr := by
    simp [path,trace,Located,roll,effect,regular,jump57,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      e.codeImage,e.entry,e.live,Kept,initial,AtPC,im,im0,g0]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.ScoreRejected.X86_64
