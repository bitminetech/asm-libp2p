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

theorem runSplit (e : Boundary r b s q) (lo : 6 ≤ j) (le : j ≤ k)
    (block : Block q (k+1) pos) (start : Splitting b s t q j (k+1) pos) :
    ∃ u, Segment r b t (record b s q (.split k pos)) u ∧ Splitting b s u q j k pos ∧
      u.mem = applyEdits write (ptr s) (out s) t.mem (edits q (.split k pos)) := by
  let path : List (Fin 62) := [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]
  obtain ⟨⟨⟨pc,live,keep,sp⟩,state,size,order,width,hd⟩,pp,blk,before⟩ := start
  have hi := block.2.1
  have max := e.valid.upper
  have hs := headSlot e.valid (show k ≤ q.top by omega)
  have ub := upperBlock block (Nat.le_trans lo le)
  obtain ⟨sa,sb,sc,off⟩ := blockSlots e.valid ub
  have diff := widthsNe (show j < k+1 by omega) (by omega)
  have shr := shrink (show k+1 ≤ 41 by omega)
  have prev : ptr s+word (head (k+1))-8#64 = ptr s+word (head k) := by
    rw [←nextHead]
    bv_omega
  have dec := decOrder k
  have w1 := Before.store e.valid before hs (Nat.ne_of_lt (headBelow e.valid (by omega : k ≤ q.top))) (word (pos+2^k))
  have w2 := Before.store e.valid w1 sa (by omega) (freeTag k)
  have w3 := Before.store e.valid w2 sb (by omega) (-1#64)
  have w4 := Before.store e.valid w3 sc (by omega) (-1#64)
  have im0 := loaded e before.1
  have im1 := loaded e w1.1
  have im2 := loaded e w2.1
  have im3 := loaded e w3.1
  have im4 := loaded e w4.1
  have gw0 := (e.slotRights _ hs).2
  have gw1 := (e.slotRights _ sa).2
  have gw2 := (e.slotRights _ sb).2
  have gw3 := (e.slotRights _ sc).2
  have c145 : canonical (b+145#64) = true := e.c145
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,Kept,read,write,ret,BitVec.ofNat_add,BitVec.add_assoc,freeTag,HeapFree.freeTag,HeapFree.flag] at pc live keep sp state size order width hd pp blk diff shr prev dec im0 im1 im2 im3 im4 gw0 gw1 gw2 gw3 c145
  have all : ∀ d g l : Val, 209#64 + l = 145#64 → 207#64 + (2#64 + l) = 145#64 →
      Located b t path ∧ trace t path = record b s q (.split k pos) ∧
      (∀ o ∈ record b s q (.split k pos), permits r o) ∧
      (Loop s (seq d g l t path) q (b+145) k (word (2^j)) ∧ (seq d g l t path).regs.r10 = word pos ∧ (seq d g l t path).regs.r11 = ptr s+word (q.start+pos)) ∧ (seq d g l t path).mem = write (write (write (write (t.mem) (ptr s+word (head k)) (word (pos+2^k))) (ptr s+word (q.start+(pos+2^k))) (freeTag k)) (ptr s+word (q.start+(pos+2^k)+8)) (-1#64)) (ptr s+word (q.start+(pos+2^k)+16)) (-1#64) := by
    intro d g l back1 back2
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      effect,effectWith,load,shiftRight,cmp,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c21,e.c58,e.c61,e.c95,e.c145,e.c209,e.c232,geFlag,aboveFlag,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,seq,back1,back2,
      BitVec.add_assoc,freeTag,HeapFree.freeTag,HeapFree.flag,BitVec.ofNat_add,store,pc,live,keep,sp,state,size,order,width,hd,pp,blk,diff,shr,prev,dec,im0,im1,im2,im3,im4,gw0,gw1,gw2,gw3,c145]
  have run := all (-37) (-34) (-64) (by decide +kernel) (by decide +kernel)
  rw [seq_back] at run
  obtain ⟨loc,tr,ok,held,mem⟩ := run
  refine ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),⟨held.1,held.2.1,held.2.2,by rw [mem]; exact w4⟩,?_⟩
  rw [mem]
  rfl

end Libp2p.HeapAlloc.X86_64
