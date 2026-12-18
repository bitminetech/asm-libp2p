import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.YamuxEmitX86_64Words
namespace Libp2p.YamuxEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

private theorem d2 : Value.trunc .d 2#64 = 2#64 := rfl
private theorem d8 : Value.trunc .d 8#64 = 8#64 := rfl

@[local simp] private theorem fx151 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 151 s = load s .rax (s.regs.rsp+40) 5 := rfl
@[local simp] private theorem fx152 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 152 s = store s (s.regs.rsp+16) s.regs.rax 5 := rfl
@[local simp] private theorem fx153 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 153 s = (s.setReg .q .r8 s.regs.rax).setRip (s.rip+3) := rfl
@[local simp] private theorem fx154 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 154 s = (s.setReg .q .rdi s.regs.r12).setRip (s.rip+3) := rfl
@[local simp] private theorem fx155 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 155 s = (s.setReg .d .rsi 0).setRip (s.rip+5) := rfl
@[local simp] private theorem fx156 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 156 s = OnStreamClose.X86_64.zero s .rdx 2 := rfl
@[local simp] private theorem fx157 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 157 s = load s .rcx (s.regs.rsp+8) 5 := rfl
@[local simp] private theorem fx158 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 158 s = store s (s.regs.rsp+32) s.regs.rsi 5 := rfl
@[local simp] private theorem fx159 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 159 s = store s (s.regs.rsp+40) s.regs.rdx 5 := rfl
@[local simp] private theorem fx160 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 160 s = store s (s.regs.rsp+48) s.regs.rcx 5 := rfl
@[local simp] private theorem fx161 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 161 s = store s (s.regs.rsp+56) s.regs.r8 5 := rfl
@[local simp] private theorem fx162 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 162 s = store s (s.regs.rsp+80) s.regs.rdi 5 := rfl
@[local simp] private theorem fx163 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 163 s = (s.setReg .q .rdi (s.regs.rsp+32)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx164 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 164 s = (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx165 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 165 s = (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx166 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 166 s = (s.setReg .q .rcx (s.regs.rsp+56)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx167 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 167 s = (s.setReg .q .r8 (s.regs.rsp+64)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx168 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 168 s = callEffect (-982) s := rfl

theorem step_writeCall (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.writeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,start,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have queue : c.queue = h::xs := ok.1
  have testOk : c.credit ≠ 0 ∧ ¬c.room q < 13 := ok.2
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 13 := ok.2.2
  have canCall := e.childCanonical (Job.header (writing q c h))
  have linkW := e.linkW
  have idAt := (e.stack 8 (by decide)).1
  have len : read t.mem ((buffers s).args+8) = (ChunkTake.count (take q c h)) := ans
  have lenAt := (e.stack 40 (by decide)).1
  have grant0 := (e.stack 16 (by decide)).2
  have old16x0 := stackOther s t.mem (ChunkTake.count (take q c h)) 0 16 (by decide) (by decide) (by decide)
  have old16x8 := stackOther s t.mem (ChunkTake.count (take q c h)) 8 16 (by decide) (by decide) (by decide)
  have old16x24 := stackOther s t.mem (ChunkTake.count (take q c h)) 24 16 (by decide) (by decide) (by decide)
  have set16 := stored t.mem (frame s+word 16) (ChunkTake.count (take q c h))
  have stable0 : Stable (rest s q) (spills s) (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) := st.word (stackRest s q 16 (by decide) (by decide))
  have image0 := loaded e (allChanges stable0)
  have grant1 := (e.stack 32 (by decide)).2
  have old32x0 := stackOther s (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) 0 0 32 (by decide) (by decide) (by decide)
  have old32x8 := stackOther s (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) 0 8 32 (by decide) (by decide) (by decide)
  have old32x16 := stackOther s (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) 0 16 32 (by decide) (by decide) (by decide)
  have old32x24 := stackOther s (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) 0 24 32 (by decide) (by decide) (by decide)
  have set32 := stored (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0
  have stable1 : Stable (rest s q) (spills s) (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) := stable0.word (stackRest s q 32 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := (e.stack 40 (by decide)).2
  have old40x0 := stackOther s (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) 0 0 40 (by decide) (by decide) (by decide)
  have old40x8 := stackOther s (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) 0 8 40 (by decide) (by decide) (by decide)
  have old40x16 := stackOther s (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) 0 16 40 (by decide) (by decide) (by decide)
  have old40x24 := stackOther s (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) 0 24 40 (by decide) (by decide) (by decide)
  have skip40x32 := stackOther s (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) 0 32 40 (by decide) (by decide) (by decide)
  have set40 := stored (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0
  have stable2 : Stable (rest s q) (spills s) (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) := stable1.word (stackRest s q 40 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have grant3 := (e.stack 48 (by decide)).2
  have old48x0 := stackOther s (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) q.id 0 48 (by decide) (by decide) (by decide)
  have old48x8 := stackOther s (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) q.id 8 48 (by decide) (by decide) (by decide)
  have old48x16 := stackOther s (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) q.id 16 48 (by decide) (by decide) (by decide)
  have old48x24 := stackOther s (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) q.id 24 48 (by decide) (by decide) (by decide)
  have skip48x32 := stackOther s (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) q.id 32 48 (by decide) (by decide) (by decide)
  have skip48x40 := stackOther s (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) q.id 40 48 (by decide) (by decide) (by decide)
  have set48 := stored (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id
  have stable3 : Stable (rest s q) (spills s) (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) := stable2.word (stackRest s q 48 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have grant4 := (e.stack 56 (by decide)).2
  have old56x0 := stackOther s (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (ChunkTake.count (take q c h)) 0 56 (by decide) (by decide) (by decide)
  have old56x8 := stackOther s (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (ChunkTake.count (take q c h)) 8 56 (by decide) (by decide) (by decide)
  have old56x16 := stackOther s (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (ChunkTake.count (take q c h)) 16 56 (by decide) (by decide) (by decide)
  have old56x24 := stackOther s (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (ChunkTake.count (take q c h)) 24 56 (by decide) (by decide) (by decide)
  have skip56x32 := stackOther s (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (ChunkTake.count (take q c h)) 32 56 (by decide) (by decide) (by decide)
  have skip56x40 := stackOther s (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (ChunkTake.count (take q c h)) 40 56 (by decide) (by decide) (by decide)
  have skip56x48 := stackOther s (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (ChunkTake.count (take q c h)) 48 56 (by decide) (by decide) (by decide)
  have set56 := stored (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))
  have stable4 : Stable (rest s q) (spills s) (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) := stable3.word (stackRest s q 56 (by decide) (by decide))
  have image4 := loaded e (allChanges stable4)
  have grant5 := (e.stack 80 (by decide)).2
  have old80x0 := stackOther s (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) ((buffers s).pos q c) 0 80 (by decide) (by decide) (by decide)
  have old80x8 := stackOther s (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) ((buffers s).pos q c) 8 80 (by decide) (by decide) (by decide)
  have old80x16 := stackOther s (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) ((buffers s).pos q c) 16 80 (by decide) (by decide) (by decide)
  have old80x24 := stackOther s (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) ((buffers s).pos q c) 24 80 (by decide) (by decide) (by decide)
  have skip80x32 := stackOther s (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) ((buffers s).pos q c) 32 80 (by decide) (by decide) (by decide)
  have skip80x40 := stackOther s (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) ((buffers s).pos q c) 40 80 (by decide) (by decide) (by decide)
  have skip80x48 := stackOther s (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) ((buffers s).pos q c) 48 80 (by decide) (by decide) (by decide)
  have skip80x56 := stackOther s (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) ((buffers s).pos q c) 56 80 (by decide) (by decide) (by decide)
  have set80 := stored (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)
  have stable5 : Stable (rest s q) (spills s) (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) := stable4.word (stackRest s q 80 (by decide) (by decide))
  have image5 := loaded e (allChanges stable5)
  have link0 := linkSkip s (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 0 (by decide)
  have link8 := linkSkip s (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 8 (by decide)
  have link16 := linkSkip s (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 16 (by decide)
  have link24 := linkSkip s (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 24 (by decide)
  have link32 := linkSkip s (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 32 (by decide)
  have link40 := linkSkip s (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 40 (by decide)
  have link48 := linkSkip s (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 48 (by decide)
  have link56 := linkSkip s (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 56 (by decide)
  have link80 := linkSkip s (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 80 (by decide)
  have retAt := stored (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (link s) (resume b (⟨.writeCall h xs,c⟩ : Edge).op)
  have stableLink : Stable (rest s q) (spills s) (write (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (link s) (resume b (⟨.writeCall h xs,c⟩ : Edge).op)) := stable5.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,take,Record.header,opening,YamuxEmit.grant,writing,bit] at conn stream pos limit addr state flags wire start pc sp live k1 k2 k3 k4 k5 im ok1 ok2 difference roomNat canCall linkW idAt len lenAt grant0 old16x0 old16x8 old16x24 set16 image0 grant1 old32x0 old32x8 old32x16 old32x24 set32 image1 grant2 old40x0 old40x8 old40x16 old40x24 skip40x32 set40 image2 grant3 old48x0 old48x8 old48x16 old48x24 skip48x32 skip48x40 set48 image3 grant4 old56x0 old56x8 old56x16 old56x24 skip56x32 skip56x40 skip56x48 set56 image4 grant5 old80x0 old80x8 old80x16 old80x24 skip80x32 skip80x40 skip80x48 skip80x56 set80 image5 link0 link8 link16 link24 link32 link40 link48 link56 link80 retAt
  let y := roll t (code q ⟨.writeCall h xs,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.writeCall h xs,c⟩) →
      Located b t (code q ⟨.writeCall h xs,c⟩) ∧
      trace t (code q ⟨.writeCall h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.writeCall h xs,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.writeCall h xs,c⟩, permits r o) ∧
      y.mem = (write (write (write (write (write (write (write t.mem (frame s+word 16) (ChunkTake.count (take q c h))) (frame s+word 32) 0) (frame s+word 40) 0) (frame s+word 48) q.id) (frame s+word 56) (ChunkTake.count (take q c h))) (frame s+word 80) ((buffers s).pos q c)) (link s) (resume b (⟨.writeCall h xs,c⟩ : Edge).op)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.writeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.header (writing q c h))) y ∧ packed (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.header (writing q c h))) (read y.mem) (buffers s).args ∧
      (∀ r, (Job.header (writing q c h)) = .header r → read y.mem ((buffers s).args+48) = ((buffers s).pos q c)) := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,take,Record.header,opening,YamuxEmit.grant,writing,bit,mask80,ne80,trunc80,d80,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,select,d2,d4,d8,
      conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,ok1,ok2,difference,roomNat,canCall,linkW,idAt,len,lenAt,grant0,old16x0,old16x8,old16x24,set16,image0,grant1,old32x0,old32x8,old32x16,old32x24,set32,image1,grant2,old40x0,old40x8,old40x16,old40x24,skip40x32,set40,image2,grant3,old48x0,old48x8,old48x16,old48x24,skip48x32,skip48x40,set48,image3,grant4,old56x0,old56x8,old56x16,old56x24,skip56x32,skip56x40,skip56x48,set56,image4,grant5,old80x0,old80x8,old80x16,old80x24,skip80x32,skip80x40,skip80x48,skip80x56,set80,image5,link0,link8,link16,link24,link32,link40,link48,link56,link80,retAt]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.writeCall h xs,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stableLink
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.writeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((((((agree.localStore (privateOf (stackStore s 16 (by decide))) (ChunkTake.count (take q c h))).localStore (privateOf (stackStore s 32 (by decide))) 0).localStore (privateOf (stackStore s 40 (by decide))) 0).localStore (privateOf (stackStore s 48 (by decide))) q.id).localStore (privateOf (stackStore s 56 (by decide))) (ChunkTake.count (take q c h))).localStore (privateOf (stackStore s 80 (by decide))) ((buffers s).pos q c)).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (⟨.writeCall h xs,c⟩ : Edge).op))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (writing q c h))) rfl stableY keptY regsY argsY packY posY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.YamuxEmit.X86_64
