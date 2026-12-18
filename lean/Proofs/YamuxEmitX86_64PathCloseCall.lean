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

@[local simp] private theorem fx180 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 180 s = load s .rax (s.regs.rsp) 4 := rfl
@[local simp] private theorem fx181 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 181 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 8) s.undefBit.1 s.flags)).setRip (s.rip+6) := rfl
@[local simp] private theorem fx182 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 182 s = if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+134) else s.setRip (s.rip+6) := rfl
@[local simp] private theorem fx183 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 183 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 16) s.undefBit.1 s.flags)).setRip (s.rip+6) := rfl
@[local simp] private theorem fx184 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 184 s = if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+126) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx185 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 185 s = (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3) := rfl
@[local simp] private theorem fx186 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 186 s = ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx187 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 187 s = (s.setFlags (Flags.sub .q s.regs.rcx 12 s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx188 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 188 s = if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+132) else s.setRip (s.rip+6) := rfl
@[local simp] private theorem fx189 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 189 s = (s.setReg .q .rdi s.regs.r12).setRip (s.rip+3) := rfl
@[local simp] private theorem fx190 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 190 s = (s.setReg .d .rsi 1).setRip (s.rip+5) := rfl
@[local simp] private theorem fx191 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 191 s = (s.setReg .d .rdx 4).setRip (s.rip+5) := rfl
@[local simp] private theorem fx192 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 192 s = load s .rcx (s.regs.rsp+8) 5 := rfl
@[local simp] private theorem fx193 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 193 s = OnStreamClose.X86_64.zero s .r8 3 := rfl
@[local simp] private theorem fx194 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 194 s = store s (s.regs.rsp+32) s.regs.rsi 5 := rfl
@[local simp] private theorem fx195 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 195 s = store s (s.regs.rsp+40) s.regs.rdx 5 := rfl
@[local simp] private theorem fx196 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 196 s = store s (s.regs.rsp+48) s.regs.rcx 5 := rfl
@[local simp] private theorem fx197 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 197 s = store s (s.regs.rsp+56) s.regs.r8 5 := rfl
@[local simp] private theorem fx198 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 198 s = store s (s.regs.rsp+80) s.regs.rdi 5 := rfl
@[local simp] private theorem fx199 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 199 s = (s.setReg .q .rdi (s.regs.rsp+32)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx200 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 200 s = (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx201 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 201 s = (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx202 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 202 s = (s.setReg .q .rcx (s.regs.rsp+56)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx203 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 203 s = (s.setReg .q .r8 (s.regs.rsp+64)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx204 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 204 s = callEffect (-1146) s := rfl

theorem step_closeCall (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.closeCall,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,start,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have testOk : needsClose c ∧ ¬c.room q < 12 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  obtain ⟨closing,unmarked⟩ := ok1
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have stack := e.stack 0 (by decide)
  have roomNat : ¬(c.room q).toNat < 12 := ok.2
  have canCall := e.childCanonical (Job.header (Record.finish (c.pos q)))
  have linkW := e.linkW
  have idAt := (e.stack 8 (by decide)).1
  have grant0 := (e.stack 32 (by decide)).2
  have old32x0 := stackOther s t.mem 1 0 32 (by decide) (by decide) (by decide)
  have old32x8 := stackOther s t.mem 1 8 32 (by decide) (by decide) (by decide)
  have old32x16 := stackOther s t.mem 1 16 32 (by decide) (by decide) (by decide)
  have old32x24 := stackOther s t.mem 1 24 32 (by decide) (by decide) (by decide)
  have set32 := stored t.mem (frame s+word 32) 1
  have stable0 : Stable (rest s q) (spills s) (write t.mem (frame s+word 32) 1) := st.word (stackRest s q 32 (by decide) (by decide))
  have image0 := loaded e (allChanges stable0)
  have grant1 := (e.stack 40 (by decide)).2
  have old40x0 := stackOther s (write t.mem (frame s+word 32) 1) 4 0 40 (by decide) (by decide) (by decide)
  have old40x8 := stackOther s (write t.mem (frame s+word 32) 1) 4 8 40 (by decide) (by decide) (by decide)
  have old40x16 := stackOther s (write t.mem (frame s+word 32) 1) 4 16 40 (by decide) (by decide) (by decide)
  have old40x24 := stackOther s (write t.mem (frame s+word 32) 1) 4 24 40 (by decide) (by decide) (by decide)
  have skip40x32 := stackOther s (write t.mem (frame s+word 32) 1) 4 32 40 (by decide) (by decide) (by decide)
  have set40 := stored (write t.mem (frame s+word 32) 1) (frame s+word 40) 4
  have stable1 : Stable (rest s q) (spills s) (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) := stable0.word (stackRest s q 40 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := (e.stack 48 (by decide)).2
  have old48x0 := stackOther s (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) q.id 0 48 (by decide) (by decide) (by decide)
  have old48x8 := stackOther s (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) q.id 8 48 (by decide) (by decide) (by decide)
  have old48x16 := stackOther s (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) q.id 16 48 (by decide) (by decide) (by decide)
  have old48x24 := stackOther s (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) q.id 24 48 (by decide) (by decide) (by decide)
  have skip48x32 := stackOther s (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) q.id 32 48 (by decide) (by decide) (by decide)
  have skip48x40 := stackOther s (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) q.id 40 48 (by decide) (by decide) (by decide)
  have set48 := stored (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id
  have stable2 : Stable (rest s q) (spills s) (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) := stable1.word (stackRest s q 48 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have grant3 := (e.stack 56 (by decide)).2
  have old56x0 := stackOther s (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) 0 0 56 (by decide) (by decide) (by decide)
  have old56x8 := stackOther s (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) 0 8 56 (by decide) (by decide) (by decide)
  have old56x16 := stackOther s (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) 0 16 56 (by decide) (by decide) (by decide)
  have old56x24 := stackOther s (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) 0 24 56 (by decide) (by decide) (by decide)
  have skip56x32 := stackOther s (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) 0 32 56 (by decide) (by decide) (by decide)
  have skip56x40 := stackOther s (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) 0 40 56 (by decide) (by decide) (by decide)
  have skip56x48 := stackOther s (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) 0 48 56 (by decide) (by decide) (by decide)
  have set56 := stored (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0
  have stable3 : Stable (rest s q) (spills s) (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) := stable2.word (stackRest s q 56 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have grant4 := (e.stack 80 (by decide)).2
  have old80x0 := stackOther s (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) ((buffers s).pos q c) 0 80 (by decide) (by decide) (by decide)
  have old80x8 := stackOther s (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) ((buffers s).pos q c) 8 80 (by decide) (by decide) (by decide)
  have old80x16 := stackOther s (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) ((buffers s).pos q c) 16 80 (by decide) (by decide) (by decide)
  have old80x24 := stackOther s (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) ((buffers s).pos q c) 24 80 (by decide) (by decide) (by decide)
  have skip80x32 := stackOther s (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) ((buffers s).pos q c) 32 80 (by decide) (by decide) (by decide)
  have skip80x40 := stackOther s (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) ((buffers s).pos q c) 40 80 (by decide) (by decide) (by decide)
  have skip80x48 := stackOther s (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) ((buffers s).pos q c) 48 80 (by decide) (by decide) (by decide)
  have skip80x56 := stackOther s (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) ((buffers s).pos q c) 56 80 (by decide) (by decide) (by decide)
  have set80 := stored (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)
  have stable4 : Stable (rest s q) (spills s) (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) := stable3.word (stackRest s q 80 (by decide) (by decide))
  have image4 := loaded e (allChanges stable4)
  have link0 := linkSkip s (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.closeCall,c⟩ : Edge).op) 0 (by decide)
  have link8 := linkSkip s (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.closeCall,c⟩ : Edge).op) 8 (by decide)
  have link16 := linkSkip s (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.closeCall,c⟩ : Edge).op) 16 (by decide)
  have link24 := linkSkip s (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.closeCall,c⟩ : Edge).op) 24 (by decide)
  have link32 := linkSkip s (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.closeCall,c⟩ : Edge).op) 32 (by decide)
  have link40 := linkSkip s (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.closeCall,c⟩ : Edge).op) 40 (by decide)
  have link48 := linkSkip s (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.closeCall,c⟩ : Edge).op) 48 (by decide)
  have link56 := linkSkip s (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.closeCall,c⟩ : Edge).op) 56 (by decide)
  have link80 := linkSkip s (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (resume b (⟨.closeCall,c⟩ : Edge).op) 80 (by decide)
  have retAt := stored (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (link s) (resume b (⟨.closeCall,c⟩ : Edge).op)
  have stableLink : Stable (rest s q) (spills s) (write (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (link s) (resume b (⟨.closeCall,c⟩ : Edge).op)) := stable4.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,take,Record.header,opening,YamuxEmit.grant,writing,bit] at conn stream pos limit addr state flags wire start pc sp live k1 k2 k3 k4 k5 im ok2 closing unmarked difference stack roomNat canCall linkW idAt grant0 old32x0 old32x8 old32x16 old32x24 set32 image0 grant1 old40x0 old40x8 old40x16 old40x24 skip40x32 set40 image1 grant2 old48x0 old48x8 old48x16 old48x24 skip48x32 skip48x40 set48 image2 grant3 old56x0 old56x8 old56x16 old56x24 skip56x32 skip56x40 skip56x48 set56 image3 grant4 old80x0 old80x8 old80x16 old80x24 skip80x32 skip80x40 skip80x48 skip80x56 set80 image4 link0 link8 link16 link24 link32 link40 link48 link56 link80 retAt
  let y := roll t (code q ⟨.closeCall,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.closeCall,c⟩) →
      Located b t (code q ⟨.closeCall,c⟩) ∧
      trace t (code q ⟨.closeCall,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.closeCall,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.closeCall,c⟩, permits r o) ∧
      y.mem = (write (write (write (write (write (write t.mem (frame s+word 32) 1) (frame s+word 40) 4) (frame s+word 48) q.id) (frame s+word 56) 0) (frame s+word 80) ((buffers s).pos q c)) (link s) (resume b (⟨.closeCall,c⟩ : Edge).op)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.closeCall,c⟩) ∧
      Args (instanceAt b s q ⟨.closeCall,c⟩ (Job.header (Record.finish (c.pos q)))) y ∧ packed (instanceAt b s q ⟨.closeCall,c⟩ (Job.header (Record.finish (c.pos q)))) (read y.mem) (buffers s).args ∧
      (∀ r, (Job.header (Record.finish (c.pos q))) = .header r → read y.mem ((buffers s).args+48) = ((buffers s).pos q c)) := by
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
      conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,ok2,closing,unmarked,difference,stack,Nat.not_lt_of_le roomNat,canCall,linkW,idAt,grant0,old32x0,old32x8,old32x16,old32x24,set32,image0,grant1,old40x0,old40x8,old40x16,old40x24,skip40x32,set40,image1,grant2,old48x0,old48x8,old48x16,old48x24,skip48x32,skip48x40,set48,image2,grant3,old56x0,old56x8,old56x16,old56x24,skip56x32,skip56x40,skip56x48,set56,image3,grant4,old80x0,old80x8,old80x16,old80x24,skip80x32,skip80x40,skip80x48,skip80x56,set80,image4,link0,link8,link16,link24,link32,link40,link48,link56,link80,retAt]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.closeCall,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stableLink
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.closeCall,c⟩) y.mem := by
    rw [mem,modelCall]
    exact ((((((agree.localStore (privateOf (stackStore s 32 (by decide))) 1).localStore (privateOf (stackStore s 40 (by decide))) 4).localStore (privateOf (stackStore s 48 (by decide))) q.id).localStore (privateOf (stackStore s 56 (by decide))) 0).localStore (privateOf (stackStore s 80 (by decide))) ((buffers s).pos q c)).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (⟨.closeCall,c⟩ : Edge).op))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (Record.finish (c.pos q)))) rfl stableY keptY regsY argsY packY posY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.YamuxEmit.X86_64
