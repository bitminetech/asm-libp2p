import Proofs.SeenExpireX86_64Memory
namespace Libp2p.SeenExpire.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Row} {xs : List Row}

theorem beginHeader (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s) t ∧ AtPC s t (b+23) (spills s) := by
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  have one := changed (unchanged s.mem (localBytes s)) (slot s) s.regs.rdi
    (fun _ z => stackRange (j:=8) (by decide) (by rw [slotEq] at z;exact z))
  have im0 := loaded e (widen one (fun _ z => .inl z))
  have two := changed one (slot s+8) s.regs.rsi (fun _ z => stackRange (j:=16) (by decide) (by rw [slotEq,BitVec.add_assoc] at z; exact z))
  have im1 := loaded e (widen two (fun _ z => .inl z))
  have three := changed two (slot s+16) s.regs.rdx (fun _ z => stackRange (j:=24) (by decide) (by rw [slotEq,BitVec.add_assoc] at z; exact z))
  have im2 := loaded e (widen three (fun _ z => .inl z))
  have g0 := (e.stack 8 (by decide)).2
  have g1 := (e.stack 16 (by decide)).2
  have g2 := (e.stack 24 (by decide)).2
  have g3 := (e.stack 32 (by decide)).2
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot] at im im0 im1 im2 g0 g1 g2 g3
  let path : List (Fin 33) := [0,1,2,3,4]
  have all : Located b s path ∧ trace s path = initial b s ∧
      (∀ o ∈ initial b s, permits r o) ∧ AtPC s (roll s path) (b+23) (spills s) := by
    simp [path,trace,Located,roll,effect,regular,jump89,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      e.codeImage,e.entry,e.live,Kept,initial,AtPC,im,im0,im1,im2,g0,g1,g2,g3]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.SeenExpire.X86_64
