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

theorem runFinish (e : Boundary r b s q) (block : Block q k pos)
    (start : Splitting b s t q k k pos) :
    ∃ u, Segment r b t (record b s q (.finish k pos)) u ∧ Done s u q ∧
      u.mem = applyEdits write (ptr s) (out s) t.mem (edits q (.finish k pos)) := by
  let path : List (Fin 62) := [37, 38, 53, 54, 55, 56, 57, 58]
  obtain ⟨⟨⟨pc,live,keep,sp⟩,state,size,order,width,hd⟩,pp,blk,before⟩ := start
  obtain ⟨slot,_,_,off⟩ := blockSlots e.valid block
  have after := Before.store e.valid before slot (by omega) (word k)
  have wh := intactStore after.1 (usageSlot e.valid) (word (q.used+2^k))
  have im0 := loaded e before.1
  have im1 := loaded e after.1
  have used := after.2
  have sum : word q.used + word (2^k) = word (q.used+2^k) := (BitVec.ofNat_add ..).symm
  have gw := (e.slotRights _ slot).2
  obtain ⟨gr,gu⟩ := e.slotRights _ (usageSlot e.valid)
  have im2 := loaded e wh
  have eqRet : (write (write t.mem (ptr s+word (q.start+pos)) (word k)) (ptr s+1976) (word (q.used+2^k))).readSize .q s.regs.rsp = ret s :=
    wh.read (fun _ h o => (e.separate _ o).2.1 h)
  have retCan := e.canonicalRet
  have c209 : canonical (b+209#64) = true := e.c209
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,Kept,read,write,ret] at pc live keep sp state size order width hd pp blk im0 im1 used sum gw gr gu im2 eqRet retCan c209
  have all : Located b t path ∧ trace t path = record b s q (.finish k pos) ∧
      (∀ o ∈ record b s q (.finish k pos), permits r o) ∧
      (Preserved s (roll t path) ∧ (roll t path).regs.rax = 0) ∧ (roll t path).mem = write (write t.mem (ptr s+word (q.start+pos)) (word k)) (ptr s+1976) (word (q.used+2^k)) := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      effect,effectWith,load,shiftRight,cmp,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c21,e.c58,e.c61,e.c95,e.c145,e.c209,e.c232,geFlag,aboveFlag,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,
      BitVec.add_assoc,store,zero,e.readReturn,(show Value.trunc .d 0#64 = 0#64 by decide),pc,live,keep,sp,state,size,order,width,hd,pp,blk,im0,im1,used,sum,gw,gr,gu,im2,eqRet,retCan,c209]
  obtain ⟨loc,tr,ok,held,mem⟩ := all
  refine ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),⟨held.1,held.2,by rw [mem]; exact wh⟩,?_⟩
  rw [mem]
  rfl

end Libp2p.HeapAlloc.X86_64
