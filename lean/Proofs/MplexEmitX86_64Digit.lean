import Proofs.MplexEmitDecimal
import Proofs.ShellClockX86_64Arithmetic
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Loop
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}


private theorem byTen (v : Word) :
    Value.divPairU .q 0#64 v 10#64 = some (v/10#64,v%10#64) := by
  rw [show (0#64) = (0 : Val) by rfl,ShellClock.X86_64.narrow v 10#64 (by decide)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [ShellClock.word,BitVec.toNat_ofNat,BitVec.toNat_umod]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < (10#64).toNat)) (by decide))

private theorem asciiWrite (m : Mem) (d v : Word) :
    m.writeSize .b d (Value.trunc .b (Value.trunc .d (Value.trunc .d v + 48#64))) = m.write d ((v+48#64).setWidth 8) := by
  simp only [Mem.writeSize,show Size.b.bytes = 1 from rfl,Mem.writeN,Value.trunc,
    BitVec.setWidth_and,show Size.b.mask.setWidth 8 = 255#8 from rfl,
    show Size.d.mask.setWidth 8 = 255#8 from rfl,
    show ∀ y : BitVec 8, y &&& 255#8 = y from fun _ => BitVec.and_allOnes,
    show ∀ v w : Word, (v+w).setWidth 8 = v.setWidth 8 + w.setWidth 8 from
      fun v w => BitVec.setWidth_add v w (by decide)]

theorem belowDigit (s : Cpu) (m : Mem) (k j : Nat) (hi : k+8 ≤ 32) (hj : j < 20) (x : BitVec 8) :
    read (m.write (frame s + 32 + word j) x) (frame s+word k) = read m (frame s+word k) := by
  apply readAside (P:=fun a => a = frame s + 32 + word j)
  · exact fun a ne => Mem.read_write_ne _ _ _ _ ne
  rintro _ ⟨l,hl,rfl⟩
  intro eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [word,BitVec.toNat_add,BitVec.toNat_ofNat,show (32 : Word).toNat = 32 by rfl] at this
  omega
@[local simp] private theorem fx41 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 41 s = OnStreamClose.X86_64.zero s .rdx 2 := rfl
@[local simp] private theorem fx42 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 42 s = ShellClock.X86_64.Linux.divStep s s.regs.rcx (s.rip+3) := rfl
@[local simp] private theorem fx43 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 43 s = ((s.setFlags (Flags.add .d (Value.trunc .d s.regs.rdx) 48 s.flags)).setReg .d .rdx (Value.trunc .d (Value.trunc .d s.regs.rdx + 48))).setRip (s.rip+3) := rfl
@[local simp] private theorem fx44 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 44 s = ({s with mem := s.mem.writeSize .b (s.regs.rsp+s.regs.r8+32) (Value.trunc .b s.regs.rdx)} : Cpu).setRip (s.rip+5) := rfl
@[local simp] private theorem fx45 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 45 s = ((s.setFlags (Flags.inc .q s.regs.r8 s.flags)).setReg .q .r8 (s.regs.r8+1)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx46 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 46 s = (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx47 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 47 s = if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(-21)) else s.setRip (s.rip+2) := rfl

def atDigit (b : Word) (s : Cpu) (q : Request) (c : Cursor)
    (done : Bool) (j : Nat) (v : Word) (t : Cpu) :=
  t.rip = (if done then b+182 else b+161) ∧ Carry s q c t ∧
  t.regs.r12 = (buffers s).pos q c ∧ t.regs.r8 = word j ∧
  t.regs.rax = v ∧ t.regs.rcx = 10

theorem digitStep (e : Boundary r b s q initial) (c : Cursor)
    (a : Word) (j : Nat) (v : Word) (bound : j < 20)
    (st : Stable (rest s q) (spills s) t.mem)
    (ctrl : atDigit b s q c false j v t) :
    ∃ y, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c a (frame s+32+word j) [41, 42, 43, 44, 45, 46, 47]) y ∧
      y.mem = Mem.write t.mem (frame s+32+word j) (decimal v) ∧ Stable (rest s q) (spills s) y.mem ∧
      atDigit b s q c (decide (v/10 = 0)) (j+1) (v/10) y := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,pos,count,value,ten⟩ := ctrl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 161 (by decide)
  have grant := (e.stackByte (32+j) (by omega)).2
  have loc : rest s q (frame s+32+word j) :=
    .inl ⟨32+j,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have offset : word j+32 = 32+word j := BitVec.add_comm _ _
  have st' : Stable (rest s q) (spills s) (Mem.write t.mem (frame s+32+word j) (decimal v)) := byteStable st loc (decimal v)
  have image := loaded e (allChanges st')

  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,decimal] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc im grant image pos count value ten canon offset
  let y := roll t [41, 42, 43, 44, 45, 46, 47]
  have check : ∀ y : Cpu, y = roll t [41, 42, 43, 44, 45, 46, 47] →
      Located b t [41, 42, 43, 44, 45, 46, 47] ∧ trace t [41, 42, 43, 44, 45, 46, 47] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c a (frame s+32+word j) [41, 42, 43, 44, 45, 46, 47] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c a (frame s+32+word j) [41, 42, 43, 44, 45, 46, 47], permits r o) ∧
      y.mem = Mem.write t.mem (frame s+32+word j) (decimal v) ∧ atDigit b s q c (decide (v/10 = 0)) (j+1) (v/10) y := by
    intro y hy
    by_cases hz : v/10#64 = 0#64 <;>

      simp (config := { implicitDefEqProofs := false }) [hy,event,block,trace,Located,roll,atDigit,kept,Carry,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,decimal,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,ShellClock.X86_64.Linux.divStep,byTen,Cpu.setMdPair,asciiWrite,hz,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,im,grant,image,pos,count,value,ten,canon,offset]
  obtain ⟨loc,tr,perm,mem,post⟩ := check y rfl
  refine ⟨y,?_,mem,?_,post⟩
  · rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  · rw [mem]; exact st'

end Libp2p.MplexEmit.X86_64
