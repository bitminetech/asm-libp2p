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


theorem pop0 (e : Boundary r b s q) (h : Saved s q m) :
    peek m (slot s) = s.regs.rdi := by
  simp only [slotEq,BitVec.add_assoc]
  refine (untouched e h 8 (by decide) (by decide)).trans ?_
  unfold spills
  simp only [slotEq,BitVec.add_assoc]
  refine (freshWord (y:=frame s+32) s.regs.rcx ?_).trans ?_
  · exact fun _ ha => apart (p:=frame s) (i:=8) (j:=32) (by decide) (by decide) (by decide) ha
  refine (freshWord (y:=frame s+24) s.regs.rdx ?_).trans ?_
  · exact fun _ ha => apart (p:=frame s) (i:=8) (j:=24) (by decide) (by decide) (by decide) ha
  refine (freshWord (y:=frame s+16) s.regs.rsi ?_).trans ?_
  · exact fun _ ha => apart (p:=frame s) (i:=8) (j:=16) (by decide) (by decide) (by decide) ha
  exact readStored _ _ _

theorem pop1 (e : Boundary r b s q) (h : Saved s q m) :
    peek m (slot s+8) = s.regs.rsi := by
  simp only [slotEq,BitVec.add_assoc]
  refine (untouched e h 16 (by decide) (by decide)).trans ?_
  unfold spills
  simp only [slotEq,BitVec.add_assoc]
  refine (freshWord (y:=frame s+32) s.regs.rcx ?_).trans ?_
  · exact fun _ ha => apart (p:=frame s) (i:=16) (j:=32) (by decide) (by decide) (by decide) ha
  refine (freshWord (y:=frame s+24) s.regs.rdx ?_).trans ?_
  · exact fun _ ha => apart (p:=frame s) (i:=16) (j:=24) (by decide) (by decide) (by decide) ha
  exact readStored _ _ _

theorem pop2 (e : Boundary r b s q) (h : Saved s q m) :
    peek m (slot s+16) = s.regs.rdx := by
  simp only [slotEq,BitVec.add_assoc]
  refine (untouched e h 24 (by decide) (by decide)).trans ?_
  unfold spills
  simp only [slotEq,BitVec.add_assoc]
  refine (freshWord (y:=frame s+32) s.regs.rcx ?_).trans ?_
  · exact fun _ ha => apart (p:=frame s) (i:=24) (j:=32) (by decide) (by decide) (by decide) ha
  exact readStored _ _ _

theorem pop3 (e : Boundary r b s q) (h : Saved s q m) :
    peek m (slot s+24) = s.regs.rcx := by
  simp only [slotEq,BitVec.add_assoc]
  refine (untouched e h 32 (by decide) (by decide)).trans ?_
  unfold spills
  simp only [slotEq,BitVec.add_assoc]
  exact readStored _ _ _

end Libp2p.SeenExpire.X86_64
