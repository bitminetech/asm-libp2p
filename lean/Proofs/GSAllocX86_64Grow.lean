import Proofs.GSAllocX86_64Back
namespace Libp2p.GSAlloc.X86_64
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

theorem runGrow (e : Boundary r b s q) (lo : 6 ≤ k) (hi : k ≤ q.top) (no : ¬fits q k)
    (start : Sizing b s t q k) :
    ∃ u, Segment r b t (record b s q (.grow k)) u ∧ Sizing b s u q (k+1) := by
  let path : List (Fin 67) := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  obtain ⟨⟨⟨pc,live,keep,sp⟩,state,size,order,width,hd⟩,dst,mem0⟩ := start
  have capt := e.fields.capacity
  have cr := (e.slotRights _ (sizeSlot e.valid)).1
  have cmp0 := Nat.not_lt.mpr (atCapacity e.valid hi)
  have cmp1 := mt (fitsBit e.valid lo hi).mp no
  have nxt := nextHead k
  have wid := nextWidth k
  have ord := incOrder k
  have c25 : canonical (b+25#64) = true := e.c25
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,Kept,read,write,ret] at pc live keep sp state size order width hd dst mem0 capt cr cmp0 cmp1 nxt wid ord c25
  have all : ∀ d g l : Val, 62#64 + d = 25#64 → 60#64 + (2#64 + d) = 25#64 →
      Located b t path ∧ trace t path = record b s q (.grow k) ∧
      (∀ o ∈ record b s q (.grow k), permits r o) ∧
      Sizing b s (seq d g l t path) q (k+1) := by
    intro d g l back1 back2
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      effect,effectWith,load,shiftRight,cmp,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c25,e.c62,e.c65,e.c99,e.c149,e.c237,e.c260,geFlag,aboveFlag,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,seq,back1,back2,
      BitVec.add_assoc,pc,live,keep,sp,state,size,order,width,hd,dst,mem0,capt,cr,cmp0,cmp1,nxt,wid,ord,c25]
  have run := all (-37) (-34) (-64) (by decide +kernel) (by decide +kernel)
  rw [seq_back] at run
  obtain ⟨loc,tr,ok,held⟩ := run
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held⟩

end Libp2p.GSAlloc.X86_64
