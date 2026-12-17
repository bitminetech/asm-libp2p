import Proofs.McPutX86_64Work
namespace Libp2p.McPut.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem joinKept (l : Kept s t) (r : Kept t u) : Kept s u := by
  unfold Kept at *
  grind

private theorem endsAt {rights : IdxAdd.X86_64.Rights} {base stop : Val}
    {s t : Cpu} {events : List Observation}
    (run : IdxAdd.X86_64.FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

theorem dropReturn (e : Boundary r b s q) (d : Live s t (b+29))
    (mem : t.mem = saved s) (f : full q) (state : ptr t = ptr s) (input : arg t = arg s) :
    ∃ x v, Part r b s q dropPath t x ∧ Piece r b s q x v .remove ∧
      Live s v (b+38) ∧ v.mem = removed b s q := by
  obtain ⟨x,part,pc,run,sp,regs,m,p,y⟩ :=
    dropCall e d mem state input
  have atCall : DropArgs b s x q := by
    refine ⟨pc,run,sp,?_,p,y,m,regs.2.2.2.2.2.2.2.2.2.1⟩
    unfold ret
    rw [m,sp]
    exact stored _ _ _
  have ent := e.dropEntry f x atCall
  obtain ⟨v,evicted,abi,_,done,_⟩ := McDropTail.X86_64.verified ent
  refine ⟨x,v,part,⟨f,atCall,ent,evicted⟩,?_,?_⟩
  · refine ⟨abi.2.1.trans atCall.ret,abi.2.2.2,?_,joinKept regs abi.1⟩
    rw [abi.2.2.1,sp,link,BitVec.sub_add_cancel]
  · refine done.trans ?_
    unfold McDropTail.X86_64.result McDropTail.X86_64.spill McDropTail.X86_64.slot McDropTail.X86_64.frame
    change McDropTail.X86_64.ptr x = _ at p
    change McDropTail.X86_64.arg x = _ at y
    rw [p,y,m,sp,removed,evict,if_pos f,show link s-56#64-8#64 = link s-64 by bv_omega]
    rfl

theorem indexReturn (e : Boundary r b s q) (d : Live s t (b+38))
    (mem : t.mem = removed b s q) :
    ∃ x v, Part r b s q indexPath t x ∧ Piece r b s q x v .add ∧
      Live s v (b+59) ∧ v.mem = indexed b s q := by
  obtain ⟨x,part,pc,run,sp,regs,m,p,y⟩ :=
    indexCall e d mem ((afterDrop e).rest e)
  have atCall : AddArgs b s x q := by
    refine ⟨pc,run,sp,?_,p,y,m,regs.2.2.2.2.2.2.2.2.2.1⟩
    unfold ret
    rw [m,sp]
    exact stored _ _ _
  have ent := e.addEntry x atCall
  obtain ⟨v,run',_,_,live,stack,abi,done⟩ := IdxAdd.X86_64.call ent
  refine ⟨x,v,part,⟨atCall,ent,run'⟩,?_,?_⟩
  · refine ⟨(endsAt run').trans atCall.ret,live,?_,joinKept regs ?_⟩
    · rw [stack,sp,link]; bv_omega
    · unfold IdxAdd.X86_64.Preserved at abi
      unfold Kept
      grind
  · refine done.trans ?_
    change x.regs.rdi = _ at p
    unfold IdxAdd.X86_64.expected IdxAdd.X86_64.output IdxAdd.X86_64.slot
    rw [p,m]
    simp only [indexed,addIndex,McDropTail.X86_64.write,word,BitVec.ofNat_mul]

end Libp2p.McPut.X86_64
