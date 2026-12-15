import Proofs.HeapAllocX86_64Back
namespace Libp2p.HeapAlloc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 45000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

variable {k j pos : Nat}

theorem runReady (e : Boundary r b s q) (lo : 6 ≤ k) (hi : k ≤ q.top) (yes : fits q k)
    (start : Sizing b s t q k) :
    ∃ u, Segment r b t (record b s q (.ready k)) u ∧ Seeking b s u q k k := by
  let path : List (Fin 62) := [4, 5, 6, 7, 8, 9, 14]
  obtain ⟨⟨⟨pc,live,keep,sp⟩,state,size,order,width,hd⟩,dst,mem0⟩ := start
  have capt := e.fields.capacity
  have cr := (e.slotRights _ (sizeSlot e.valid)).1
  have cmp0 := Nat.not_lt.mpr (atCapacity e.valid hi)
  have cmp1 := (fitsBit e.valid lo hi).mpr yes
  have c58 : canonical (b+58#64) = true := e.c58
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,Kept,read,write,ret] at pc live keep sp state size order width hd dst mem0 capt cr cmp0 cmp1 c58
  have all : Located b t path ∧ trace t path = record b s q (.ready k) ∧
      (∀ o ∈ record b s q (.ready k), permits r o) ∧
      Seeking b s (roll t path) q k k := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      effect,effectWith,load,shiftRight,cmp,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c21,e.c58,e.c61,e.c95,e.c145,e.c209,e.c232,geFlag,aboveFlag,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,
      BitVec.add_assoc,pc,live,keep,sp,state,size,order,width,hd,dst,mem0,capt,cr,cmp0,cmp1,c58]
  obtain ⟨loc,tr,ok,held⟩ := all
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held⟩

end Libp2p.HeapAlloc.X86_64
