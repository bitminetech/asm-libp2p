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

theorem runAdvance (e : Boundary r b s q) (lo : 6 ≤ j) (le : j ≤ k) (hi : k < q.top) (empty : q.first k = none)
    (start : Seeking b s t q j k) :
    ∃ u, Segment r b t (record b s q (.advance k)) u ∧ Seeking b s u q j (k+1) := by
  let path : List (Fin 62) := [15, 16, 17, 18, 19, 20, 21, 22, 23]
  obtain ⟨⟨⟨pc,live,keep,sp⟩,state,size,order,width,hd⟩,dst,mem0⟩ := start
  have capt := e.fields.capacity
  have cr := (e.slotRights _ (sizeSlot e.valid)).1
  have hd0 := e.fields.first k (Nat.le_trans lo le) (Nat.le_of_lt hi)
  rw [empty] at hd0
  change _ = -1#64 at hd0
  have hr := (e.slotRights _ (headSlot e.valid (Nat.le_of_lt hi))).1
  have cmp0 : word (2^k) ≠ word q.capacity := Ne.symm (widthsNe hi (Nat.le_trans e.valid.upper (by decide)))
  have nxt := nextHead k
  have wid := nextWidth k
  have ord := incOrder k
  have c61 : canonical (b+61#64) = true := e.c61
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,Kept,read,write,ret] at pc live keep sp state size order width hd dst mem0 capt cr hd0 hr cmp0 nxt wid ord c61
  have all : ∀ d g l : Val, 95#64 + g = 61#64 → 93#64 + (2#64 + g) = 61#64 →
      Located b t path ∧ trace t path = record b s q (.advance k) ∧
      (∀ o ∈ record b s q (.advance k), permits r o) ∧
      Seeking b s (seq d g l t path) q j (k+1) := by
    intro d g l back1 back2
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      effect,effectWith,load,shiftRight,cmp,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c21,e.c58,e.c61,e.c95,e.c145,e.c209,e.c232,geFlag,aboveFlag,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,seq,back1,back2,
      BitVec.add_assoc,pc,live,keep,sp,state,size,order,width,hd,dst,mem0,capt,cr,hd0,hr,cmp0,nxt,wid,ord,c61]
  have run := all (-37) (-34) (-64) (by decide +kernel) (by decide +kernel)
  rw [seq_back] at run
  obtain ⟨loc,tr,ok,held⟩ := run
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held⟩

end Libp2p.HeapAlloc.X86_64
