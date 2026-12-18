import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Bytes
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

def Carry (s : Cpu) (q : Request) (_c : Cursor) (t : Cpu) :=
  t.regs.rsp = frame s ∧ t.ms = none ∧ kept s t ∧
  t.regs.rbx = dst s+q.skip ∧ t.regs.rbp = (buffers s).stream q ∧
  t.regs.r13 = dst s+q.skip+q.capacity ∧ t.regs.r14 = receipt s ∧ t.regs.r15 = ptr s

private theorem countdown (a : Val) (f : Flags) :
    Cc.eval .ne (Flags.dec .q a f) = !(a - 1#64 == 0#64) := by
  simp [Cc.eval, Flags.dec, Flags.fromResult, Flags.subResult, Value.isZero]

private theorem storeLoaded (m : Mem) (d : Val) (x : BitVec 8) :
    m.writeSize .b d (Value.trunc .b (Value.trunc .d (Value.zext .b
      (x.setWidth 64)))) = m.write d x := by
  simp [Mem.writeSize,Mem.writeN,Size.bytes,Value.trunc,Value.writeView,Value.zext]
  <;> simp [show ∀ y : BitVec 8, y &&& 255#8 = y from fun y => BitVec.and_allOnes,show Size.b.mask.setWidth 8 = 255#8 by rfl,show Size.d.mask.setWidth 8 = 255#8 by rfl]

private theorem loadByte (m : Mem) (d : Val) : m.readSize .b d = (m.read d).setWidth 64 := by
  simp [Mem.readSize,Mem.readN,Size.bytes]

@[local simp] private theorem fx101 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 101 s = (s.setReg .d .rdx (Value.zext .b (s.mem.readSize .b s.regs.rsi))).setRip (s.rip+3) := rfl
@[local simp] private theorem fx102 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 102 s = ({s with mem := s.mem.writeSize .b s.regs.r12 (Value.trunc .b s.regs.rdx)} : Cpu).setRip (s.rip+4) := rfl
@[local simp] private theorem fx103 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 103 s = ((s.setFlags (Flags.inc .q s.regs.rsi s.flags)).setReg .q .rsi (s.regs.rsi+1)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx104 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 104 s = ((s.setFlags (Flags.inc .q s.regs.r12 s.flags)).setReg .q .r12 (s.regs.r12+1)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx105 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 105 s = ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx106 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 106 s = if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(-18)) else s.setRip (s.rip+2) := rfl

def atKey (s : Cpu) (q : Request) (c : Cursor) (_h : Header)
    (loc src out : Word) (count : Nat) (t : Cpu) : Prop :=
  t.rip = loc ∧ Carry s q c t ∧
  t.regs.rsi = src ∧ t.regs.r12 = out ∧ t.regs.rcx = word count

theorem oneKey (e : Boundary r b s q initial) (c : Cursor) (h : Header)
    (src out : Word) (l : Nat) (hl : l < 20) (x : BitVec 8)
    (st : Stable (rest s q) (spills s) t.mem)
    (atLoop : atKey s q c h (b+419) src out (l+1) t)
    (hx : localBytes s src) (hd : targetBytes s q out)
    (value : Mem.read t.mem src = x) :
    ∃ u, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [101, 102, 103, 104, 105, 106]) u ∧
      u.mem = Mem.write t.mem out x ∧
      atKey s q c h (if l = 0 then b+437 else b+419) (src+1) (out+1) l u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,source,dest,left⟩ := atLoop
  have im := loaded e (allChanges st)
  have im' := loaded e (allChanges (byteStable st (outRest s q _ hd) x))
  have loadOk := stackByteAt e hx
  have storeOk := outputByteAt e hd
  have canon := e.branches 419 (by decide)
  simp [word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,read,write] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc source dest left loadOk storeOk value canon
  let y := roll t [101, 102, 103, 104, 105, 106]
  have check : ∀ y : Cpu, y = roll t [101, 102, 103, 104, 105, 106] →
      Located b t [101, 102, 103, 104, 105, 106] ∧ trace t [101, 102, 103, 104, 105, 106] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [101, 102, 103, 104, 105, 106] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [101, 102, 103, 104, 105, 106], permits r o) ∧
      y.mem = Mem.write t.mem out x ∧
      atKey s q c h (if l = 0 then b+437 else b+419) (src+1) (out+1) l y := by
    intro y hy
    by_cases hz : l = 0
    · subst l

      simp [hy,event,block,trace,Located,roll,atKey,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,read,write,
        read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,canon,im,im',countdown,Flags.subResult,loadByte,storeLoaded,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,source,dest,left,loadOk,storeOk,value]
    · have nz : BitVec.ofNat 64 l ≠ 0#64 := by bv_omega
      have ne : BitVec.ofNat 64 l + 1#64 ≠ 1#64 := by bv_omega
      simp [hy,event,block,trace,Located,roll,atKey,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,read,write,
        read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,canon,im,im',countdown,Flags.subResult,loadByte,storeLoaded,hz,nz,ne,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,source,dest,left,loadOk,storeOk,value]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ perm)

@[local simp] private theorem fx109 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 109 s = (s.setReg .d .rdx (Value.zext .b (s.mem.readSize .b s.regs.rsi))).setRip (s.rip+3) := rfl
@[local simp] private theorem fx110 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 110 s = ({s with mem := s.mem.writeSize .b s.regs.r12 (Value.trunc .b s.regs.rdx)} : Cpu).setRip (s.rip+4) := rfl
@[local simp] private theorem fx111 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 111 s = ((s.setFlags (Flags.inc .q s.regs.rsi s.flags)).setReg .q .rsi (s.regs.rsi+1)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx112 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 112 s = ((s.setFlags (Flags.inc .q s.regs.r12 s.flags)).setReg .q .r12 (s.regs.r12+1)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx113 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 113 s = ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx114 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 114 s = if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(-18)) else s.setRip (s.rip+2) := rfl

def atLen (s : Cpu) (q : Request) (c : Cursor) (_h : Header)
    (loc src out : Word) (count : Nat) (t : Cpu) : Prop :=
  t.rip = loc ∧ Carry s q c t ∧
  t.regs.rsi = src ∧ t.regs.r12 = out ∧ t.regs.rcx = word count

theorem oneLen (e : Boundary r b s q initial) (c : Cursor) (h : Header)
    (src out : Word) (l : Nat) (hl : l < 20) (x : BitVec 8)
    (st : Stable (rest s q) (spills s) t.mem)
    (atLoop : atLen s q c h (b+447) src out (l+1) t)
    (hx : localBytes s src) (hd : targetBytes s q out)
    (value : Mem.read t.mem src = x) :
    ∃ u, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [109, 110, 111, 112, 113, 114]) u ∧
      u.mem = Mem.write t.mem out x ∧
      atLen s q c h (if l = 0 then b+465 else b+447) (src+1) (out+1) l u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,source,dest,left⟩ := atLoop
  have im := loaded e (allChanges st)
  have im' := loaded e (allChanges (byteStable st (outRest s q _ hd) x))
  have loadOk := stackByteAt e hx
  have storeOk := outputByteAt e hd
  have canon := e.branches 447 (by decide)
  simp [word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,read,write] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc source dest left loadOk storeOk value canon
  let y := roll t [109, 110, 111, 112, 113, 114]
  have check : ∀ y : Cpu, y = roll t [109, 110, 111, 112, 113, 114] →
      Located b t [109, 110, 111, 112, 113, 114] ∧ trace t [109, 110, 111, 112, 113, 114] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [109, 110, 111, 112, 113, 114] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [109, 110, 111, 112, 113, 114], permits r o) ∧
      y.mem = Mem.write t.mem out x ∧
      atLen s q c h (if l = 0 then b+465 else b+447) (src+1) (out+1) l y := by
    intro y hy
    by_cases hz : l = 0
    · subst l

      simp [hy,event,block,trace,Located,roll,atLen,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,read,write,
        read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,canon,im,im',countdown,Flags.subResult,loadByte,storeLoaded,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,source,dest,left,loadOk,storeOk,value]
    · have nz : BitVec.ofNat 64 l ≠ 0#64 := by bv_omega
      have ne : BitVec.ofNat 64 l + 1#64 ≠ 1#64 := by bv_omega
      simp [hy,event,block,trace,Located,roll,atLen,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,read,write,
        read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,canon,im,im',countdown,Flags.subResult,loadByte,storeLoaded,hz,nz,ne,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,source,dest,left,loadOk,storeOk,value]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ perm)

@[local simp] private theorem fx125 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 125 s = ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx126 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 126 s = (s.setReg .d .rdx (Value.zext .b (s.mem.readSize .b (s.regs.rsp+s.regs.rcx+32)))).setRip (s.rip+5) := rfl
@[local simp] private theorem fx127 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 127 s = ({s with mem := s.mem.writeSize .b s.regs.r12 (Value.trunc .b s.regs.rdx)} : Cpu).setRip (s.rip+4) := rfl
@[local simp] private theorem fx128 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 128 s = ((s.setFlags (Flags.inc .q s.regs.r12 s.flags)).setReg .q .r12 (s.regs.r12+1)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx129 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 129 s = (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx130 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 130 s = if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(-20)) else s.setRip (s.rip+2) := rfl

def atName (s : Cpu) (q : Request) (c : Cursor) (_h : Header)
    (loc _src out : Word) (count : Nat) (t : Cpu) : Prop :=
  t.rip = loc ∧ Carry s q c t ∧
  t.regs.r12 = out ∧ t.regs.rcx = word count

theorem oneName (e : Boundary r b s q initial) (c : Cursor) (h : Header)
    (src out : Word) (l : Nat) (hl : l < 20) (x : BitVec 8)
    (st : Stable (rest s q) (spills s) t.mem)
    (atLoop : atName s q c h (b+502) src out (l+1) t)
    (hs : frame s+32 + word l = src) (hx : localBytes s src) (hd : targetBytes s q out)
    (value : Mem.read t.mem src = x) :
    ∃ u, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [125, 126, 127, 128, 129, 130]) u ∧
      u.mem = Mem.write t.mem out x ∧
      atName s q c h (if l = 0 then b+522 else b+502) (src-1) (out+1) l u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,dest,left⟩ := atLoop
  have im := loaded e (allChanges st)
  have im' := loaded e (allChanges (byteStable st (outRest s q _ hd) x))
  have loadOk := stackByteAt e hx
  have storeOk := outputByteAt e hd
  have canon := e.branches 502 (by decide)
  have sourceEq : frame s+32 + word l = src := hs
  have sourceEq' : frame s + word l + 32 = src := by rw [← sourceEq]; bv_omega
  simp [word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,read,write] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc dest left loadOk storeOk value canon sourceEq sourceEq'
  let y := roll t [125, 126, 127, 128, 129, 130]
  have check : ∀ y : Cpu, y = roll t [125, 126, 127, 128, 129, 130] →
      Located b t [125, 126, 127, 128, 129, 130] ∧ trace t [125, 126, 127, 128, 129, 130] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [125, 126, 127, 128, 129, 130] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c src out [125, 126, 127, 128, 129, 130], permits r o) ∧
      y.mem = Mem.write t.mem out x ∧
      atName s q c h (if l = 0 then b+522 else b+502) (src-1) (out+1) l y := by
    intro y hy
    by_cases hz : l = 0
    · subst l
      simp at sourceEq
      simp [hy,event,block,trace,Located,roll,atName,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,read,write,
        read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,canon,im,im',countdown,Flags.subResult,loadByte,storeLoaded,sourceEq,sourceEq',sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,dest,left,loadOk,storeOk,value]
    · have nz : BitVec.ofNat 64 l ≠ 0#64 := by bv_omega
      have ne : BitVec.ofNat 64 l + 1#64 ≠ 1#64 := by bv_omega
      simp [hy,event,block,trace,Located,roll,atName,Carry,kept,word,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.ofNat_add,ptr,dst,receipt,arg,buffers,
      Addresses.stream,Addresses.pos,read,write,
        read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,canon,im,im',countdown,Flags.subResult,loadByte,storeLoaded,sourceEq,sourceEq',hz,nz,ne,sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,dest,left,loadOk,storeOk,value]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ perm)


end Libp2p.MplexEmit.X86_64
