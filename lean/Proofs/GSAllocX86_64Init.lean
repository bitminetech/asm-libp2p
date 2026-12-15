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

theorem runInit (e : Boundary r b s q) (block : Block q k pos)
    (start : Selected b s t q j k pos) :
    ∃ u, Segment r b t (record b s q (.init pos)) u ∧ Splitting b s u q j k pos ∧
      u.mem = applyEdits write (ptr s) (out s) t.mem (edits q (.init pos)) := by
  let path : List (Fin 67) := [38, 39, 40, 41]
  obtain ⟨⟨⟨pc,live,keep,sp⟩,state,size,order,width,hd⟩,pp,blk,dst,before⟩ := start
  obtain ⟨sa,sb,sc,off⟩ := chunkSlots e.valid block
  have w1 := Before.store e.valid before sa (by omega) (-1#64)
  have w2 := Before.store e.valid w1 sb (by omega) (word q.bytes)
  have w3 := Before.store e.valid w2 sc (by omega) 0
  have im0 := loaded e before.1
  have im1 := loaded e w1.1
  have im2 := loaded e w2.1
  have rd := (before.1.read e.request).trans e.fields.request
  have ar := e.readArg
  have gw0 := (e.slotRights _ sa).2
  have gw1 := (e.slotRights _ sb).2
  have gw2 := (e.slotRights _ sc).2
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,Kept,read,write,ret,BitVec.ofNat_add,BitVec.add_assoc] at pc live keep sp state size order width hd pp blk dst im0 im1 im2 rd ar gw0 gw1 gw2
  have all : Located b t path ∧ trace t path = record b s q (.init pos) ∧
      (∀ o ∈ record b s q (.init pos), permits r o) ∧
      (Loop s (roll t path) q (b+173) k (word (2^j)) ∧ (roll t path).regs.r10 = word pos ∧ (roll t path).regs.r11 = ptr s+word (q.start+pos)) ∧ (roll t path).mem = write (write (write (t.mem) (ptr s+word (q.start+pos+16)) (-1#64)) (ptr s+word (q.start+pos+24)) (word q.bytes)) (ptr s+word (q.start+pos+32)) (0) := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      effect,effectWith,load,shiftRight,cmp,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      geFlag,aboveFlag,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,
      BitVec.add_assoc,BitVec.ofNat_add,store,pc,live,keep,sp,state,size,order,width,hd,pp,blk,dst,im0,im1,im2,rd,ar,gw0,gw1,gw2]
  obtain ⟨loc,tr,ok,held,mem⟩ := all
  refine ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),⟨held.1,held.2.1,held.2.2,by rw [mem]; exact w3⟩,?_⟩
  rw [mem]
  rfl

end Libp2p.GSAlloc.X86_64
