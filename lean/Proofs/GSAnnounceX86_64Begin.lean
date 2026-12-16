import Proofs.GSAnnounceX86_64Memory
namespace Libp2p.GSAnnounce.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}

theorem beginHeader (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s) t ∧ AtPC s t (b+20) (spills s) ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = q.start ∧ t.regs.r8 = word q.rows.length := by

  have im := loaded e (stacked s q)
  have im0 := loaded e (packed (unchanged _ _) 8 s.regs.rdi (by decide))
  have g0 := (e.stack 8 (by decide)).2
  have g1 := (e.stack 16 (by decide)).2
  have g2 := e.requestRead 8 (by decide)
  have g3 := e.requestRead 0 (by decide)
  have first := readRequest e (stacked s q) 0 (by decide)
  simp [word,peek] at first
  have start := first.trans e.header.1
  have count := (readRequest e (stacked s q) 8 (by decide)).trans e.header.2.1
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot] at im im0 g0 g1 g2 g3 start count
  let path : List (Fin 37) := [0,1,2,3,4]
  have all : Located b s path ∧ trace s path = initial b s ∧
      (∀ o ∈ initial b s, permits r o) ∧ AtPC s (roll s path) (b+20) (spills s) ∧ (roll s path).regs.rsi = s.regs.rsi ∧ (roll s path).regs.rdx = q.start ∧ (roll s path).regs.r8 = word q.rows.length := by
    simp [path,trace,Located,roll,effect,regular,jump125,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      e.codeImage,e.entry,e.live,Kept,initial,AtPC,im,im0,g0,g1,g2,g3,start,count]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSAnnounce.X86_64
