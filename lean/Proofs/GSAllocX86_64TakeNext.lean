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

theorem runTakeNext (e : Boundary r b s q) (lo : 6 ≤ j) (le : j ≤ k) (hi : k ≤ q.top) (found : q.first k = some pos)
    {y : Nat} (next : q.next pos = some y) (start : Seeking b s t q j k) :
    ∃ u, Segment r b t (record b s q (.take k pos)) u ∧ Selected b s u q j k pos ∧
      u.mem = applyEdits write (ptr s) (out s) t.mem (edits q (.take k pos)) := by
  let path : List (Fin 67) := [16, 17, 18, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]
  obtain ⟨⟨⟨pc,live,keep,sp⟩,state,size,order,width,hd⟩,dst,mem0⟩ := start
  have low := Nat.le_trans lo le
  have free := e.valid.free _ low hi _ found
  have sl := headSlot e.valid hi
  have hdr := blockSlots e.valid free.1
  have hd0 := e.fields.first _ low hi
  rw [found] at hd0
  change _ = word pos at hd0
  have nz : word pos ≠ -1#64 := notNil e.valid (header free.1)
  have st := e.fields.start
  have hr := (e.slotRights _ sl).1
  have sr := (e.slotRights _ (offSlot e.valid)).1
  have ow := e.writeOut
  have w1 := afterOut e (word (q.start+pos+16))
  have im1 := loaded e w1.1
  have rd := (outputRead e hdr.2.1 (word (q.start+pos+16))).trans (e.fields.next _ low hi _ found)
  rw [next] at rd
  change _ = word y at rd
  have w2 := Before.store e.valid w1 sl (Nat.ne_of_lt (headBelow e.valid hi)) (word y)
  have im2 := loaded e w2.1
  have nr := (e.slotRights _ hdr.2.1).1
  have hw := (e.slotRights _ sl).2
  have swap : word q.start + (word pos + ptr s) = ptr s + (word q.start + word pos) := by bv_omega
  have follow := (free.2.2 _ next).1
  have nz2 : word y ≠ -1#64 := notNil e.valid (header follow)
  have sh := blockSlots e.valid follow
  have w3 := Before.store e.valid w2 sh.2.2.1 (by have := sh.2.2.2; omega) (-1#64)
  have sw := (e.slotRights _ sh.2.2.1).2
  have addr : word y - word pos + (ptr s + (word q.start + (word pos + 16#64))) =
      ptr s + (word q.start + (word y + 16#64)) := by
    rw [BitVec.sub_eq_add_neg]
    calc
      _ = ptr s + (word q.start + (word y + ((-word pos + word pos) + 16#64))) := by ac_rfl
      _ = _ := by simp; bv_omega
  have c99 : canonical (b+99#64) = true := e.c99
  have c149 : canonical (b+149#64) = true := e.c149
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,Kept,read,write,ret,BitVec.ofNat_add,BitVec.add_assoc,freeTag,HeapFree.freeTag,HeapFree.flag] at pc live keep sp state size order width hd dst mem0 hd0 nz st hr sr ow im1 rd im2 nr hw swap nz2 sw addr c99 c149
  have all : Located b t path ∧ trace t path = record b s q (.take k pos) ∧
      (∀ o ∈ record b s q (.take k pos), permits r o) ∧
      (Loop s (roll t path) q (b+149) k (word (2^j)) ∧ (roll t path).regs.r10 = word pos ∧ (roll t path).regs.r11 = ptr s+word (q.start+pos) ∧ (roll t path).regs.rdx = out s) ∧ (roll t path).mem = write (write (write s.mem (out s) (word (q.start+pos+16))) (ptr s+word (head k)) (word y)) (ptr s+word (q.start+y+16)) (-1#64) := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      effect,effectWith,load,shiftRight,cmp,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c25,e.c62,e.c65,e.c99,e.c149,e.c237,e.c260,geFlag,aboveFlag,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,
      BitVec.add_assoc,next,BitVec.ofNat_add,store,pc,live,keep,sp,state,size,order,width,hd,dst,mem0,hd0,nz,st,hr,sr,ow,im1,rd,im2,nr,hw,swap,nz2,sw,addr,c99,c149]
  obtain ⟨loc,tr,ok,held,mem⟩ := all
  refine ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),⟨held.1,held.2.1,held.2.2.1,held.2.2.2,by rw [mem]; exact w3⟩,?_⟩
  rw [mem,mem0,edits,next]
  rfl

end Libp2p.GSAlloc.X86_64
