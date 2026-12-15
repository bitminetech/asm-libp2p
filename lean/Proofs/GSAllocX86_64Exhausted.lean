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

theorem runExhausted (e : Boundary r b s q) (lo : 6 ≤ j) (le : j ≤ q.top) (empty : q.first q.top = none)
    (start : Seeking b s t q j q.top) :
    ∃ u, Segment r b t (record b s q (.exhausted q.top)) u ∧ Done s u q ∧
      u.mem = applyEdits write (ptr s) (out s) t.mem (edits q (.exhausted q.top)) := by
  let path : List (Fin 67) := [16, 17, 18, 19, 20, 64, 65, 66]
  obtain ⟨⟨⟨pc,live,keep,sp⟩,state,size,order,width,hd⟩,dst,mem0⟩ := start
  have wh := output s q 0
  have gw := e.writeOut
  have capt := e.fields.capacity
  have cr := (e.slotRights _ (sizeSlot e.valid)).1
  have hd0 := e.fields.first _ (Nat.le_trans lo le) (Nat.le_refl q.top)
  rw [empty] at hd0
  change _ = -1#64 at hd0
  have hr := (e.slotRights _ (headSlot e.valid (Nat.le_refl q.top))).1
  have im2 := loaded e wh
  have eqRet : (write s.mem (out s) 0).readSize .q s.regs.rsp = ret s :=
    wh.read (fun _ h o => (e.separate _ o).2.1 h)
  have retCan := e.canonicalRet
  have c260 : canonical (b+260#64) = true := e.c260
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,Kept,read,write,ret] at pc live keep sp state size order width hd dst mem0 gw capt cr hd0 hr im2 eqRet retCan c260
  have all : Located b t path ∧ trace t path = record b s q (.exhausted q.top) ∧
      (∀ o ∈ record b s q (.exhausted q.top), permits r o) ∧
      (Preserved s (roll t path) ∧ (roll t path).regs.rax = 0) ∧ (roll t path).mem = write s.mem (out s) 0 := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      effect,effectWith,load,shiftRight,cmp,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c25,e.c62,e.c65,e.c99,e.c149,e.c237,e.c260,geFlag,aboveFlag,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,
      BitVec.add_assoc,store,zero,e.readReturn,(show Value.trunc .d 0#64 = 0#64 by decide),Request.capacity,pc,live,keep,sp,state,size,order,width,hd,dst,mem0,gw,capt,cr,hd0,hr,im2,eqRet,retCan,c260]
  obtain ⟨loc,tr,ok,held,mem⟩ := all
  refine ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),⟨held.1,held.2,by rw [mem]; exact wh⟩,?_⟩
  rw [mem,mem0]
  rfl

end Libp2p.GSAlloc.X86_64
