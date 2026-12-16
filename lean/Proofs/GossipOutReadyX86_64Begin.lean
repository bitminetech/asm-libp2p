import Proofs.GossipOutReadyX86_64Flags
namespace Libp2p.GossipOutReady.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}

theorem beginHeader (e : Boundary r b s q) :
    ∃ t, Segment r b s (initial b s q) t ∧ AtPC s t (if advertise q = 0 then b+59 else b+49) (marked s q) ∧ t.regs.rdi = s.regs.rdi := by
  have im := loaded e (stacked s q)
  have im0 := loaded e (packed (unchanged _ _) 8 s.regs.rdi (by decide))
  have g0 := (e.stack 8 (by decide)).2
  have g1 := (e.stack 16 (by decide)).2
  have d4 := stacked s q
  have d5 := packed d4 88 q.peer (by decide)
  have d6 := (savedMark e).stable
  have im4 := loaded e d4
  have im5 := loaded e d5
  have im6 := loaded e d6
  have flags := peerUnchanged e
  have peer := (readRequest e d4 16 (by decide)).trans e.header.2.2.1
  have bits := (readRequest e d5 24 (by decide)).trans e.header.2.2.2.1
  have ad := (readRequest e d6 32 (by decide)).trans e.header.2.2.2.2
  have g4 := (e.requestRead 16 (by decide))
  have g5 := (e.stack 88 (by decide)).2
  have g6 := e.readable
  have g7 := (e.requestRead 24 (by decide))
  have g8 := e.writable
  have g9 := (e.requestRead 32 (by decide))
  have can := e.branch 59 (by decide)
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,marked,mark] at im0 g0 g1 can im4 im5 im6 g4 g5 g6 g7 g8 g9 flags peer bits ad
  let path : List (Fin 53) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  have all : Located b s path ∧ trace s path = initial b s q ∧
      (∀ o ∈ initial b s q, permits r o) ∧
      AtPC s (roll s path) (if advertise q = 0 then b+59 else b+49) (marked s q) ∧ (roll s path).regs.rdi = s.regs.rdi := by
    by_cases skip : advertise q = 0#64 <;>
    simp [path,trace,Located,roll,effect,regular,jump137,logicReg,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,      marked,mark,skip,beq_eq_false_iff_ne,initial,e.codeImage,e.entry,e.live,Kept,AtPC,show q.peer+(s.regs.rdi+72#64) = s.regs.rdi+(q.peer+72#64) by rw [← BitVec.add_assoc,BitVec.add_comm q.peer,BitVec.add_assoc],im0,g0,g1,can,im4,im5,im6,g4,g5,g6,g7,g8,g9,flags,peer,bits,ad]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GossipOutReady.X86_64
